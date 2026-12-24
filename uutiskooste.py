#!/usr/bin/env python3
"""
Uutiskooste.

Hakee suomalaisten medioiden uutisotsikot RSS-syötteistä, niputtaa saman uutisen
eri medioista yhdeksi, kirjoittaa jokaiselle asiallisen otsikon ja tiivistelmän
Googlen Gemini-API:lla (ilmaistaso) ja tekee tuloksesta sovelluksena asennettavan
HTML-sivun. Mukana: klikkimittari, Ylen maakuntauutiset, pörssisähkö, sää,
ääneen luku ja päiväkohtainen arkisto.

Ei riippuvuuksia – pelkkä Python 3.9+.

Käyttö:
    export GEMINI_API_KEY=...              # https://aistudio.google.com/apikey
    python3 uutiskooste.py --ulos site/index.html --arkisto arkisto --ei-avausta
"""

import argparse
import gzip
import html
import json
import os
import re
import shutil
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
import zlib
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from zoneinfo import ZoneInfo

HKI = ZoneInfo("Europe/Helsinki")

# --- Asetukset -------------------------------------------------------------

# Valtakunnalliset lähteet. Saman median useampi syöte voi käyttää samaa nimeä.
# Jos osoite ei ole toimiva RSS-syöte, skripti etsii syötteen median etusivulta
# ja viimeisenä keinona Google Uutisista. Lokista näkee, mitä tapaa käytettiin.
SYOTTEET = [
    ("Yle", "https://yle.fi/rss/uutiset/paauutiset"),
    ("Yle", "https://yle.fi/rss/uutiset/tuoreimmat"),
    ("Helsingin Sanomat", "https://www.hs.fi/rss/tuoreimmat.xml"),
    ("Ilta-Sanomat", "https://www.is.fi/rss/tuoreimmat.xml"),
    ("Iltalehti", "https://www.iltalehti.fi/rss/uutiset.xml"),
    ("MTV Uutiset", "https://www.mtvuutiset.fi/api/feed/rss/uutiset_uusimmat"),
    ("Kauppalehti", "https://feeds.kauppalehti.fi/rss/main"),
    ("Aamulehti", "https://www.aamulehti.fi/rss/tuoreimmat.xml"),
    ("Turun Sanomat", "https://www.ts.fi/rss.xml"),
    ("Kaleva", "https://www.kaleva.fi/rss"),
    ("Maaseudun Tulevaisuus", "https://www.maaseuduntulevaisuus.fi/rss"),
]

# Ylen maakuntauutiset. Näitä ei tiivistetä, vaan ne näytetään omassa
# laatikossaan, josta valitset maakunnan (valinta tallentuu vain selaimeesi).
MAAKUNNAT = {
    "Etelä-Karjala": "18-141372", "Etelä-Pohjanmaa": "18-146311",
    "Etelä-Savo": "18-141852", "Kainuu": "18-141399", "Kanta-Häme": "18-138727",
    "Keski-Pohjanmaa": "18-135629", "Keski-Suomi": "18-148148",
    "Kymenlaakso": "18-131408", "Lappi": "18-139752", "Pirkanmaa": "18-146831",
    "Pohjanmaa": "18-148149", "Pohjois-Karjala": "18-141936",
    "Pohjois-Pohjanmaa": "18-148154", "Pohjois-Savo": "18-141764",
    "Päijät-Häme": "18-141401", "Satakunta": "18-139772", "Uusimaa": "18-147345",
    "Varsinais-Suomi": "18-135507",
}
MAAKUNTA_URL = "https://yle.fi/rss/t/{}/fi"
MAAKUNTA_MAX = 8

# Mallit kokeillaan järjestyksessä: jos ensimmäinen on ruuhkassa tai poistunut,
# siirrytään seuraavaan. Kaikilla on Gemini-API:n ilmaistaso.
MALLIT = ["gemini-3.8-flash", "gemini-3.6-flash", "gemini-3.5-flash-lite"]
API_URL = "https://generativelanguage.googleapis.com/v1beta/models/{malli}:generateContent"
PER_LAHDE = 14          # montako tuoreinta uutista per media
MAX_UUTISIA = 170       # montako otsikkoa lähetetään mallille yhteensä
ENINTAAN_KORTTEJA = 30  # loput näytetään Muut otsikot -listalla
ARKISTO_PAIVAA = 90     # montako päivää arkistossa säilytetään

# Gemini-kiintiön säästö: uusi tiivistys tehdään vain, kun uusia otsikoita on
# kertynyt tarpeeksi, eikä koskaan useammin kuin PAIVARAJA kertaa vuorokaudessa.
# Muulloin sivu päivitetään edellisellä tiivistyksellä (sää, sähkö ja
# lähiuutiset päivittyvät silti joka kerta).
UUSIA_VAHINTAAN = 5     # montako uutta otsikkoa tarvitaan uuteen tiivistykseen
PAIVARAJA = 24          # tiivistyksiä enintään vuorokaudessa (Suomen aikaa)
VALI_PAIVA = 40         # minuuttia: näin usein tiivistetään enintään klo 5–24
VALI_YO = 180           # minuuttia: sama klo 0–5, jolloin uutisia tulee vähän
KETJUN_ODOTUS = 20      # minuuttia vähintään ennen seuraavaa ajoa (estää jatkuvan pyörimisen)
ODOTUKSET = [30, 90, 180]   # sekuntia uusintayritysten välissä, kun Gemini on ruuhkassa
KUTSUN_AIKARAJA = 180        # sekuntia yhdelle Gemini-kutsulle
VAHINTAAN_JUTTUJA = 15       # jos malli palauttaa vähemmän, kokeillaan seuraavaa mallia
TIIVISTYKSEN_AIKARAJA = 12 * 60  # sekuntia koko tiivistykselle; sen jälkeen käytetään edellistä

SAHKO_LAHTEET = [
    "https://api.porssisahko.net/v2/latest-prices.json",
    "https://api.porssisahko.net/v1/latest-prices.json",
    "https://api.spot-hinta.fi/TodayAndDayForward",
]

UA = {"User-Agent": "Mozilla/5.0 (compatible; Uutiskooste/1.0)"}

# --- Apufunktiot -------------------------------------------------------------

TAGI_RE = re.compile(r"<[^>]+>")


def siisti(teksti):
    if not teksti:
        return ""
    teksti = TAGI_RE.sub(" ", teksti)
    teksti = html.unescape(teksti)
    return re.sub(r"\s+", " ", teksti).strip()


def lue_aika(arvo):
    if not arvo:
        return None
    try:
        dt = parsedate_to_datetime(arvo)           # RSS: RFC 822
    except (TypeError, ValueError):
        try:
            dt = datetime.fromisoformat(arvo.strip().replace("Z", "+00:00"))  # Atom
        except ValueError:
            return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt


def lataa(url, timeout=15):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


# --- RSS-haku ----------------------------------------------------------------

MEDIA_NS = "{http://search.yahoo.com/mrss/}"
ATOM = {"a": "http://www.w3.org/2005/Atom"}


def etsi_kuva(item):
    """Etsii uutisen pikkukuvan RSS:n enclosure- tai media-kentistä."""
    for enc in item.findall("enclosure"):
        if enc.get("type", "").startswith("image") and enc.get("url"):
            return enc.get("url")
    for tag in ("thumbnail", "content"):
        for m in item.iter(MEDIA_NS + tag):
            url = m.get("url")
            if url and (tag == "thumbnail" or m.get("medium") == "image"
                        or m.get("type", "").startswith("image")
                        or re.search(r"\.(jpe?g|png|webp)", url, re.I)):
                return url
    return ""


def jasenna(data, nimi):
    """Palauttaa uutislistan tai None, jos data ei ole RSS/Atom-syöte."""
    try:
        juuri = ET.fromstring(data)
    except ET.ParseError:
        return None
    uutiset = []
    for item in juuri.iter("item"):
        uutiset.append({
            "lahde": nimi,
            "otsikko": siisti(item.findtext("title")),
            "kuvaus": siisti(item.findtext("description"))[:600],
            "linkki": (item.findtext("link") or "").strip(),
            "aika": lue_aika(item.findtext("pubDate")),
            "kuva": etsi_kuva(item),
        })
    for e in juuri.findall("a:entry", ATOM):
        linkki = e.find("a:link", ATOM)
        uutiset.append({
            "lahde": nimi,
            "otsikko": siisti(e.findtext("a:title", namespaces=ATOM)),
            "kuvaus": siisti(e.findtext("a:summary", namespaces=ATOM)
                             or e.findtext("a:content", namespaces=ATOM))[:600],
            "linkki": linkki.get("href", "") if linkki is not None else "",
            "aika": lue_aika(e.findtext("a:updated", namespaces=ATOM)
                             or e.findtext("a:published", namespaces=ATOM)),
            "kuva": etsi_kuva(e),
        })
    return uutiset or None


ALT_RE = re.compile(r"<link\b[^>]*>", re.I)


def etsi_syote_sivulta(sivu_html, perus):
    """Etsii HTML-sivulta <link rel="alternate" type="application/rss+xml">."""
    for tagi in ALT_RE.findall(sivu_html):
        if "alternate" in tagi.lower() and re.search(r"(rss|atom)\+xml", tagi, re.I):
            m = re.search(r'href=["\']([^"\']+)', tagi, re.I)
            if m:
                return urllib.parse.urljoin(perus, html.unescape(m.group(1)))
    return None


def google_uutiset(nimi, domain):
    url = ("https://news.google.com/rss/search?q=" +
           urllib.parse.quote(f"site:{domain} when:1d") + "&hl=fi&gl=FI&ceid=FI:fi")
    uutiset = jasenna(lataa(url), nimi) or []
    for u in uutiset:
        u["otsikko"] = re.sub(r"\s+[-–|]\s+[^-–|]+$", "", u["otsikko"])  # " - Lähde" pois
        if u["kuvaus"].startswith(u["otsikko"][:30]):
            u["kuvaus"] = ""
    return uutiset


SYOTETILA = []     # (media, hakutapa, uutisten määrä) tilasivua varten
GEMINI_INFO = {}   # viimeksi käytetty malli


def hae_syote(nimi, url):
    """Hakee syötteen kolmella tavalla: suora osoite, etusivun syötelinkki, Google Uutiset."""
    domain = urllib.parse.urlparse(url).netloc
    data = None
    try:
        data = lataa(url)
        uutiset = jasenna(data, nimi)
        if uutiset:
            print(f"  {nimi}: {len(uutiset)} uutista")
            SYOTETILA.append((nimi, "RSS", len(uutiset)))
            return uutiset
    except Exception as e:
        print(f"  · {nimi}: {url} ei vastannut ({e})")
    try:
        etusivu = f"https://{domain}/"
        sivu = data.decode("utf-8", "replace") if data else lataa(etusivu).decode("utf-8", "replace")
        if "<rss" in sivu[:500] or "<feed" in sivu[:500]:
            raise ValueError("tyhjä syöte")
        loydetty = etsi_syote_sivulta(sivu, url) or etsi_syote_sivulta(
            lataa(etusivu).decode("utf-8", "replace"), etusivu)
        if loydetty:
            uutiset = jasenna(lataa(loydetty), nimi)
            if uutiset:
                print(f"  {nimi}: {len(uutiset)} uutista (syöte löytyi: {loydetty})")
                SYOTETILA.append((nimi, "RSS, löytyi etusivulta", len(uutiset)))
                return uutiset
    except Exception as e:
        print(f"  · {nimi}: syötettä ei löytynyt etusivulta ({e})")
    try:
        uutiset = google_uutiset(nimi, domain.removeprefix("www.").removeprefix("feeds."))
        if uutiset:
            print(f"  {nimi}: {len(uutiset)} uutista (Google Uutisten kautta)")
            SYOTETILA.append((nimi, "Google Uutiset", len(uutiset)))
            return uutiset
    except Exception as e:
        print(f"  · {nimi}: Google Uutiset ei vastannut ({e})")
    print(f"  ! {nimi}: ohitetaan, uutisia ei saatu", file=sys.stderr)
    SYOTETILA.append((nimi, "ei saatu", 0))
    return []


def hae_kaikki(tunnit):
    raja = datetime.now(timezone.utc) - timedelta(hours=tunnit)
    vanha = datetime.min.replace(tzinfo=timezone.utc)
    with ThreadPoolExecutor(max_workers=8) as ex:
        tulokset = list(ex.map(lambda kv: hae_syote(*kv), SYOTTEET))
    per_lahde, nahdyt = {}, set()
    for lista in tulokset:
        for u in lista:
            avain = u["linkki"] or u["otsikko"]
            if not u["otsikko"] or avain in nahdyt:
                continue
            if u["aika"] and u["aika"] < raja:
                continue
            nahdyt.add(avain)
            per_lahde.setdefault(u["lahde"], []).append(u)
    kaikki = []
    for lista in per_lahde.values():
        lista.sort(key=lambda u: u["aika"] or vanha, reverse=True)
        kaikki.extend(lista[:PER_LAHDE])
    kaikki.sort(key=lambda u: u["aika"] or vanha, reverse=True)
    return kaikki[:MAX_UUTISIA]


def hae_maakunnat():
    def yksi(kv):
        nimi, tunnus = kv
        try:
            uutiset = jasenna(lataa(MAAKUNTA_URL.format(tunnus)), nimi) or []
        except Exception:
            return nimi, []
        uutiset.sort(key=lambda u: u["aika"] or datetime.min.replace(tzinfo=timezone.utc),
                     reverse=True)
        return nimi, [{"o": u["otsikko"], "l": u["linkki"],
                       "a": u["aika"].isoformat() if u["aika"] else ""}
                      for u in uutiset[:MAAKUNTA_MAX] if u["otsikko"]]
    with ThreadPoolExecutor(max_workers=8) as ex:
        tulos = dict(ex.map(yksi, MAAKUNNAT.items()))
    print(f"  Maakuntauutiset: {sum(1 for v in tulos.values() if v)}/{len(MAAKUNNAT)} maakuntaa")
    return {k: v for k, v in tulos.items() if v}


# --- Pörssisähkö -------------------------------------------------------------

def hae_sahko():
    """Palauttaa {"YYYY-MM-DD": [24 tuntihintaa c/kWh sis. alv tai None]}."""
    for url in SAHKO_LAHTEET:
        try:
            data = json.loads(lataa(url))
        except Exception as e:
            print(f"  · Sähkö: {url} ei vastannut ({e})")
            continue
        rivit = data.get("prices") if isinstance(data, dict) else data
        if not isinstance(rivit, list) or not rivit:
            continue
        tunnit = {}
        for r in rivit:
            alku = r.get("startDate") or r.get("DateTime") or r.get("date")
            if "price" in r:
                hinta = float(r["price"])                     # c/kWh sis. alv
            elif "PriceWithTax" in r:
                hinta = float(r["PriceWithTax"]) * 100        # €/kWh -> c/kWh
            else:
                continue
            aika = lue_aika(alku)
            if not aika:
                continue
            t = aika.astimezone(HKI)
            tunnit.setdefault((t.date().isoformat(), t.hour), []).append(hinta)
        paivat = {}
        for (pv, h), hinnat in tunnit.items():
            paivat.setdefault(pv, [None] * 24)[h] = round(sum(hinnat) / len(hinnat), 2)
        if paivat:
            print(f"  Sähkö: {', '.join(sorted(paivat))} ({url})")
            return paivat
    print("  ! Sähkön hintoja ei saatu", file=sys.stderr)
    return {}


# --- Liikennetiedotteet ja urheilu -------------------------------------------

LIIKENNE_URL = "https://tie.digitraffic.fi/api/traffic-message/v2/traffic-announcements"
URHEILU_URL = "https://yle.fi/rss/urheilu"


def eka_piste(geom):
    """Palauttaa GeoJSON-geometrian ensimmäisen pisteen [lon, lat] tai None."""
    if not isinstance(geom, dict):
        return None
    c = geom.get("coordinates")
    while isinstance(c, list) and c and isinstance(c[0], list):
        c = c[0]
    if isinstance(c, list) and len(c) >= 2 and all(isinstance(x, (int, float)) for x in c[:2]):
        return [round(c[0], 4), round(c[1], 4)]
    return None


def hae_liikenne():
    """Voimassa olevat liikennetiedotteet (Fintraffic Digitraffic, avoin data)."""
    try:
        req = urllib.request.Request(LIIKENNE_URL, headers={
            **UA, "Digitraffic-User": "Uutiskooste", "Accept-Encoding": "gzip"})   # palvelu vaatii gzipin
        with urllib.request.urlopen(req, timeout=20) as r:
            raaka = r.read()
        data = json.loads(gzip.decompress(raaka) if raaka[:2] == b"\x1f\x8b" else raaka)
    except Exception as e:
        print(f"  ! Liikennetiedotteita ei saatu ({e})", file=sys.stderr)
        return []
    tulos = []
    for f in data.get("features", []) if isinstance(data, dict) else []:
        p = f.get("properties", {})
        ilmot = p.get("announcements") or []
        a = next((x for x in ilmot if x.get("language") == "fi"), ilmot[0] if ilmot else None)
        if not a:
            continue
        sij = a.get("location") or {}
        alueet = [x.get("name", "") for x in
                  ((a.get("locationDetails") or {}).get("areaLocation") or {}).get("areas") or []]
        # Tiepisteestä saadaan maakunta ja kunta, joiden mukaan sivu suodattaa tiedotteet
        tie = (a.get("locationDetails") or {}).get("roadAddressLocation") or {}
        for piste in (tie.get("primaryPoint") or {}, tie.get("secondaryPoint") or {}):
            alueet += [piste.get("province") or "", piste.get("municipality") or ""]
        alueet = list(dict.fromkeys(alueet))
        otsikko = siisti(a.get("title", ""))
        otsikko = re.sub(r"\s*(Liikennetiedote|Tilanne jatkuu|Tilanne muuttunut)\.", "", otsikko).strip()
        haitat = ", ".join(x.get("name", "") for x in a.get("features") or [] if x.get("name"))
        paikka = re.sub(r"^.*?Tarkempi paikka:\s*", "", siisti(sij.get("description")))
        teksti = " · ".join(x for x in (siisti(a.get("comment")), haitat, paikka) if x)
        if len(teksti) > 260:
            teksti = teksti[:260].rsplit(" ", 1)[0].rstrip(" ·,.") + "…"
        tulos.append({"o": otsikko[:160], "t": teksti,
                      "al": [x for x in alueet if x], "p": eka_piste(f.get("geometry")),
                      "a": p.get("releaseTime") or ""})
    print(f"  Liikennetiedotteet: {len(tulos)}")
    return tulos


def hae_urheilu():
    try:
        uutiset = jasenna(lataa(URHEILU_URL), "Yle Urheilu") or []
    except Exception as e:
        print(f"  ! Urheiluotsikoita ei saatu ({e})", file=sys.stderr)
        return []
    uutiset.sort(key=lambda u: u["aika"] or datetime.min.replace(tzinfo=timezone.utc), reverse=True)
    return [{"o": u["otsikko"], "l": u["linkki"], "a": u["aika"].isoformat() if u["aika"] else ""}
            for u in uutiset[:6] if u["otsikko"]]



# --- Säävaroitukset (Ilmatieteen laitos) ja revontulet (NOAA SWPC) ------------

VAROITUS_URL = "https://alerts.fmi.fi/cap/feed/atom_fi-FI.xml"
KP_URL = "https://services.swpc.noaa.gov/products/noaa-planetary-k-index-forecast.json"
CAP = "{urn:oasis:names:tc:emergency:cap:1.2}"


def ohenna(pisteet, enintaan=40):
    if len(pisteet) <= enintaan:
        return pisteet
    askel = len(pisteet) / enintaan
    return [pisteet[int(i * askel)] for i in range(enintaan)]


def hae_varoitukset():
    """Voimassa olevat säävaroitukset alueineen (kunnat/merialueet, yksinkertaistetut rajat)."""
    try:
        juuri = ET.fromstring(lataa(VAROITUS_URL, timeout=30))
    except Exception as e:
        print(f"  ! Säävaroituksia ei saatu ({e})", file=sys.stderr)
        return []
    nyt = datetime.now(timezone.utc)
    halyt, korvatut = [], set()
    for entry in juuri.findall("a:entry", ATOM):
        alert = entry.find(f"a:content/{CAP}alert", ATOM)
        if alert is None:
            continue
        if alert.findtext(CAP + "msgType") == "Cancel":
            continue
        for viite in (alert.findtext(CAP + "references") or "").split():
            osat = viite.split(",")
            if len(osat) >= 2:
                korvatut.add(osat[1])
        info = next((i for i in alert.findall(CAP + "info")
                     if i.findtext(CAP + "language") == "fi-FI"), None)
        if info is None:
            continue
        loppu = lue_aika(info.findtext(CAP + "expires"))
        if loppu and loppu < nyt:
            continue
        param = {p.findtext(CAP + "valueName"): p.findtext(CAP + "value")
                 for p in info.findall(CAP + "parameter")}
        alueet = []
        for a in info.findall(CAP + "area"):
            pts = []
            for pari in (a.findtext(CAP + "polygon") or "").split():
                try:
                    la, lo = pari.split(",")
                    pts.append([round(float(la), 3), round(float(lo), 3)])
                except ValueError:
                    pass
            alueet.append({"n": a.findtext(CAP + "areaDesc") or "", "p": ohenna(pts)})
        halyt.append({
            "id": alert.findtext(CAP + "identifier") or "",
            "o": siisti(info.findtext(CAP + "headline")),
            "t": siisti(info.findtext(CAP + "description")),
            "v": siisti(param.get("typicalImpacts", ""))[:300],
            "c": param.get("color", ""), "tapaus": info.findtext(CAP + "event") or "",
            "a": info.findtext(CAP + "onset") or "", "e": info.findtext(CAP + "expires") or "",
            "al": alueet,
        })
    halyt = [h for h in halyt if h["id"] not in korvatut]
    print(f"  Säävaroitukset: {len(halyt)}")
    return halyt


def hae_kp():
    """Kp-indeksin ennuste (3 h välein), revontulien todennäköisyyttä varten."""
    try:
        data = json.loads(lataa(KP_URL, timeout=20))
    except Exception as e:
        print(f"  ! Kp-ennustetta ei saatu ({e})", file=sys.stderr)
        return []
    rivit = []
    if data and isinstance(data[0], list):          # vanha muoto: otsikkorivi + listat
        otsikko = data[0]
        data = [dict(zip(otsikko, r)) for r in data[1:]]
    for r in data:
        try:
            t = r["time_tag"].replace(" ", "T")
            rivit.append({"t": t if t.endswith("Z") else t + "Z", "kp": round(float(r["kp"]), 2),
                          "h": r.get("observed") != "observed"})
        except (KeyError, TypeError, ValueError):
            continue
    raja = (datetime.now(timezone.utc) - timedelta(hours=6)).strftime("%Y-%m-%dT%H")
    rivit = [r for r in rivit if r["t"][:13] >= raja]
    print(f"  Kp-ennuste: {len(rivit)} jaksoa")
    return rivit


# --- Historia: viikon trendi, liittyvät jutut ja haku --------------------------

STOP = {"että", "joka", "jotka", "mutta", "myös", "sekä", "kuin", "ovat", "ollut", "olla",
        "tämä", "siitä", "sitä", "mikä", "miten", "kertoo", "kertoi", "uusi", "uuden",
        "vuoden", "vuonna", "jälkeen", "mukaan", "aikana", "otsikosta", "selviä", "tapahtui"}


def sanat(teksti):
    """Karkea suomen 'stemmaus': sanojen 5 ensimmäistä kirjainta."""
    return {w[:5] for w in re.findall(r"[a-zåäö0-9]+", (teksti or "").lower())
            if len(w) >= 4 and w not in STOP}


def paa_linkki(j, uutiset, klikit):
    idt = [i for i in j.get("uutiset", []) if isinstance(i, int) and 0 <= i < len(uutiset)]
    if not idt:
        return ""
    return uutiset[next((i for i in idt if i not in klikit), idt[0])]["linkki"]


def paivita_historia(historia, tulos, uutiset, paiva):
    klikit = {i for i in tulos.get("klikkiotsikot", []) if isinstance(i, int)}
    mittari = {nimi: [n, k] for nimi, k, n, _ in klikkimittari(uutiset, klikit, tulos.get("mittari"))}
    jutut = [{"o": j.get("otsikko", ""), "t": j.get("tiivistelma", "")[:300],
              "l": paa_linkki(j, uutiset, klikit), "c": j.get("luokka", "Muut")}
             for j in tulos.get("jutut", [])]
    historia.setdefault("paivat", {})[paiva] = {"mittari": mittari, "jutut": jutut, "tapa": 2}
    raja = (datetime.fromisoformat(paiva) - timedelta(days=ARKISTO_PAIVAA)).date().isoformat()
    historia["paivat"] = {d: v for d, v in historia["paivat"].items() if d >= raja}
    return historia


def liittyvat(jutt, historia, tanaan, paivia=14, enintaan=3):
    A = sanat(jutt.get("otsikko", "") + " " + jutt.get("tiivistelma", ""))
    if len(A) < 3:
        return []
    raja = (datetime.fromisoformat(tanaan) - timedelta(days=paivia)).date().isoformat()
    ehdokkaat = []
    for d, v in (historia or {}).get("paivat", {}).items():
        if not (raja <= d < tanaan):
            continue
        for h in v.get("jutut", []):
            B = sanat(h["o"] + " " + h["t"])
            yht = len(A & B)
            if yht >= 3 and yht / max(1, min(len(A), len(B))) >= 0.3:
                ehdokkaat.append((yht, d, h))
    ehdokkaat.sort(key=lambda x: (x[0], x[1]), reverse=True)
    nahdyt, tulos = set(), []
    for _, d, h in ehdokkaat:
        if h["l"] in nahdyt or h["o"] in nahdyt:
            continue
        nahdyt.update((h["l"], h["o"]))
        tulos.append((d, h))
        if len(tulos) >= enintaan:
            break
    return tulos


def jatkuvat_tarinat(jutut, historia, tanaan, enintaan=5):
    """Tämän päivän jutut, joiden aiheesta on uutisoitu vähintään kahtena aiempana päivänä."""
    tarinat = []
    for j in jutut:
        paivat = {}
        for d, h in liittyvat(j, historia, tanaan, paivia=14, enintaan=30):
            paivat.setdefault(d, h)
        if len(paivat) >= 2:
            tarinat.append((j, sorted(paivat.items())))
    tarinat.sort(key=lambda t: -len(t[1]))
    return tarinat[:enintaan]


def viikon_trendi(historia, tanaan):
    paivat = sorted(d for d in (historia or {}).get("paivat", {})
                    if d <= tanaan and historia["paivat"][d].get("tapa") == 2)[-7:]   # vain vertailukelpoiset
    if len(paivat) < 2:
        return [], []
    lahteet = sorted({s for d in paivat for s in historia["paivat"][d]["mittari"]})
    rivit = []
    for s in lahteet:
        arvot = []
        for d in paivat:
            nk = historia["paivat"][d]["mittari"].get(s)
            arvot.append(round(100 * nk[1] / nk[0]) if nk and nk[0] else None)
        ok = [a for a in arvot if a is not None]
        if ok:
            rivit.append((s, arvot, round(sum(ok) / len(ok))))
    rivit.sort(key=lambda r: -r[2])
    return paivat, rivit


def kirjoita_haku(arkisto, historia):
    nahdyt, rivit = set(), []
    for d in sorted(historia.get("paivat", {}), reverse=True):
        for h in historia["paivat"][d]["jutut"]:
            k = h["l"] or h["o"]
            if k in nahdyt:
                continue
            nahdyt.add(k)
            rivit.append({"p": d, "o": h["o"], "t": h["t"], "l": h["l"]})
    (arkisto / "haku.json").write_text(json.dumps(rivit, ensure_ascii=False), encoding="utf-8")


# --- Push-ilmoitukset (ntfy.sh, valinnainen) ---------------------------------

def laheta_ilmoitukset(tulos, uutiset, tila, aihe):
    klikit = {i for i in tulos.get("klikkiotsikot", []) if isinstance(i, int)}
    ilmoitetut = tila.get("ilmoitetut", [])
    for j in tulos.get("jutut", []):
        if int(j.get("tarkeys", 0) or 0) < 5:
            continue
        linkki = paa_linkki(j, uutiset, klikit)
        tunnukset = [avain(uutiset[i]) for i in j.get("uutiset", [])
                     if isinstance(i, int) and 0 <= i < len(uutiset)] + [j.get("otsikko", "")]
        uudet = [x for x in tunnukset if x and x not in ilmoitetut]
        if len(uudet) < len([x for x in tunnukset if x]):   # jokin saman tapahtuman jutuista on jo ilmoitettu
            ilmoitetut += uudet
            continue
        viesti = {"topic": aihe, "title": j.get("otsikko", "")[:200],
                  "message": j.get("tiivistelma", "")[:900] or j.get("otsikko", ""),
                  "tags": ["newspaper"], "priority": 4}
        if linkki:
            viesti["click"] = linkki
        try:
            req = urllib.request.Request("https://ntfy.sh/", data=json.dumps(viesti).encode(),
                                         headers={"content-type": "application/json"})
            urllib.request.urlopen(req, timeout=15).read()
            print(f"  Ilmoitus lähetetty: {viesti['title']}")
            ilmoitetut += uudet
        except Exception as e:
            print(f"  ! Ilmoitusta ei saatu lähetettyä ({e})", file=sys.stderr)
    tila["ilmoitetut"] = ilmoitetut[-600:]


# --- Tiivistys Geminin avulla ---------------------------------------------

OHJE = """Olet uutistoimittaja. Saat listan suomalaisten medioiden uutisia
(otsikko + ingressi). Monet otsikot ovat klikkiotsikoita, jotka piilottavat asian.

Tehtäväsi:
1. Niputa samaa tapahtumaa käsittelevät uutiset yhdeksi jutuksi. Valitse
   tärkeimmät noin 25 juttua (vähintään 20, enintään 30), jos uutisia riittää.
   Ota mukaan kaikki tapahtumat, joista kertoo useampi uutinen, ja lisäksi
   juttuja monipuolisesti eri luokista, myös kotimaasta, kulttuurista ja
   urheilusta. Valitsematta jääneet otsikot näytetään lukijalle erikseen.
2. Kirjoita jokaiselle jutulle asiallinen, informatiivinen otsikko, joka kertoo
   suoraan mitä tapahtui (ei kysymyksiä, ei arvoituksia, ei "katso kuvat").
3. Kirjoita 1–3 lauseen tiivistelmä VAIN annettujen tietojen perusteella.
   Jos ingressi ei kerro asiaa, sano se suoraan (esim. "Otsikosta ei selviä,
   mitä tapahtui.") äläkä arvaa.
4. Anna luokka: Kotimaa, Ulkomaat, Talous, Politiikka, Urheilu, Kulttuuri,
   Tiede ja teknologia, Viihde tai Muut.
5. Anna tärkeys 1–5 (5 = laajasti merkittävä uutinen, 1 = viihde/juoru).
6. Arvioi JOKAINEN annettu uutinen erikseen, myös ne, joita et valinnut jutuiksi.
   Kirjoita kenttään "arviot" jokaiselle id:lle yksi sana. Käytä samaa testiä
   kaikille: kertooko otsikko yksinään, mitä tapahtui tai mistä asiassa on kyse?
   Jos kertoo, arvio on "ok", vaikka aihe olisi kevyt, viihteellinen tai järkyttävä.
   Jos ei kerro tai otsikko johtaa harhaan, valitse parhaiten sopiva tyyppi:
   "arvoitus" (piilottaa asian: "tämä", "näin", "et usko"), "liioittelu"
   (yliampuvat sanat), "tunne" (pelottelu, raivo, kauhistelu asian sijasta),
   "sitaatti" (irrallinen lainaus ilman asiayhteyttä), "kysymys" (kysyy eikä
   vastaa), "katso" ("katso kuvat/video"), "lista" ("5 syytä..."),
   "puhuttelu" ("sinäkin", "tarkista heti"), "muu".

7. Valitse klikkiotsikoista päivän pahin (eniten asiaa piilottava tai harhaanjohtava).
   ÄLÄ valitse uutista, joka koskee kuolemaa, onnettomuutta, väkivaltaa, rikoksen
   uhria, sairautta tai muuta ihmisen kärsimystä. Jos sopivaa ei ole, anna null.
   Kirjoita kenttään "mista" AINA yksi asiallinen lause siitä, mistä uutisessa
   oikeasti on kyse (ingressin perusteella), ja kenttään "miksi" yksi lyhyt,
   hyväntuulinen mutta asiallinen perustelu, miksi otsikko on klikkiotsikko.

8. Kirjoita jokaiselle jutulle myös selkokielinen tiivistelmä kenttään "selko":
   1–3 lyhyttä lausetta, yleisiä sanoja, ei vierasperäisiä termejä eikä
   lyhenteitä ilman selitystä. Sisältö sama kuin tavallisessa tiivistelmässä.
9. Kirjoita jutuille, joiden tärkeys on 3 tai enemmän, kenttään "tausta"
   1–2 lausetta siitä, miksi asia on uutinen ja mihin laajempaan asiayhteyteen
   se liittyy. Käytä vain varmaa, yleisesti tunnettua taustatietoa äläkä keksi
   tapahtumasta mitään uutta. Jos et ole varma, jätä kenttä tyhjäksi.
   Muille jutuille "tausta" on tyhjä merkkijono.

11. Kirjoita jokaiselle jutulle myös lyhyt otsikko kenttään "lyhyt": enintään 40 merkkiä,
   asiallinen, kertoo mitä tapahtui. Vältä yli 12 kirjaimen sanoja (esim. "teatteri"
   eikä "Kansallisteatteri", "USA" eikä "Yhdysvallat"). Tätä käytetään kotinäytön widgetissä.
10. Poimi kenttään "tanaan" enintään 6 uutisissa mainittua asiaa, jotka
   tapahtuvat tänään tai lähipäivinä (esim. äänestys, ottelu, tiedotustilaisuus,
   lakko, voimaan tuleva muutos). Käytä vain uutisissa mainittuja tietoja äläkä
   keksi aikoja. "milloin" on lyhyt aika ("tänään klo 18", "keskiviikkona"),
   "mita" yksi lause ja "id" uutisen id. Jos sellaisia ei ole, anna tyhjä lista.

Kirjoita lopuksi 3–5 lauseen yleiskatsaus päivän tärkeimmistä uutisista ja
sama selkokielellä kenttään "yleiskatsaus_selko".

Vastaa PELKKÄNÄ JSONina tässä muodossa, ei muuta tekstiä:
{
  "yleiskatsaus": "...",
  "yleiskatsaus_selko": "...",
  "jutut": [
    {"otsikko": "...", "lyhyt": "...", "tiivistelma": "...", "selko": "...", "tausta": "...",
     "luokka": "...", "tarkeys": 3, "uutiset": [0, 4]}
  ],
  "arviot": {"0": "ok", "1": "ok", "2": "arvoitus", "3": "ok"},
  "tanaan": [{"milloin": "tänään klo 18", "mita": "...", "id": 3}],
  "pahin": {"id": 7, "mista": "...", "miksi": "..."}
}
Kentässä "uutiset" ovat alkuperäisten uutisten id-numerot. Kentässä "arviot" on
oltava jokainen annettu id."""


def paivays():
    t = datetime.now(HKI)
    vk = ["maanantai", "tiistai", "keskiviikko", "torstai", "perjantai", "lauantai", "sunnuntai"]
    return f"Tänään on {vk[t.weekday()]} {t.day}.{t.month}.{t.year}, kello on {t:%H.%M}."


def kutsu_gemini(uutiset, mallit, avain):
    # Median nimeä ei kerrota mallille, jottei se vaikuta klikkiarvioon.
    rivit = [f"[{i}] {u['otsikko']}\n    {u['kuvaus']}" for i, u in enumerate(uutiset)]
    tavoite = min(VAHINTAAN_JUTTUJA, len(uutiset) // 4)
    paras = None      # suppea vastaus talteen siltä varalta, ettei parempaa tule
    runko = json.dumps({
        "systemInstruction": {"parts": [{"text": OHJE}]},
        "contents": [{"role": "user",
                      "parts": [{"text": paivays() + "\n\nUutiset:\n\n" + "\n".join(rivit)}]}],
        "generationConfig": {"responseMimeType": "application/json",
                             "temperature": 0.2},
    }).encode()
    viimeisin = None
    # 503/429/500 ovat yleensä hetkellistä ruuhkaa: kokeillaan kaikki mallit,
    # odotetaan ja yritetään uudelleen.
    alku = time.monotonic()
    for kierros, odotus in enumerate(ODOTUKSET + [None]):
        hetkellinen = False
        for malli in mallit:
            jaljella = TIIVISTYKSEN_AIKARAJA - (time.monotonic() - alku)
            if jaljella < 20 and paras:
                break
            if jaljella < 20:
                raise RuntimeError(f"Tiivistyksen aikaraja ({TIIVISTYKSEN_AIKARAJA // 60} min) täyttyi. "
                                   f"Viimeisin virhe: {viimeisin}")
            req = urllib.request.Request(
                API_URL.format(malli=malli), data=runko,
                headers={"x-goog-api-key": avain, "content-type": "application/json"},
            )
            try:
                with urllib.request.urlopen(req, timeout=min(KUTSUN_AIKARAJA, jaljella)) as r:
                    vastaus = json.load(r)
                osat = vastaus["candidates"][0]["content"]["parts"]
                teksti = "".join(o.get("text", "") for o in osat)
                tulos = pura_json(teksti)
                if not isinstance(tulos, dict) or not isinstance(tulos.get("jutut"), list):
                    raise KeyError("vastauksesta puuttuu jutut")
                maara = len(tulos["jutut"])
                if paras is None or maara > len(paras[1]["jutut"]):
                    paras = (malli, tulos)
                if maara >= tavoite:
                    print(f"  käytetty malli: {malli} ({maara} juttua)")
                    GEMINI_INFO["malli"] = malli
                    return tulos
                viimeisin = f"{malli}: vain {maara} juttua (tavoite {tavoite})"
            except urllib.error.HTTPError as e:
                viimeisin = f"{malli}: HTTP {e.code} {e.read().decode(errors='replace')[:300]}"
                hetkellinen |= e.code >= 500      # 429 = kiintiö täynnä: odottelu ei auta
            except (KeyError, IndexError, json.JSONDecodeError, OSError) as e:
                viimeisin = f"{malli}: {e}"
                hetkellinen = True
            print(f"  ! {viimeisin}", file=sys.stderr)
        if paras or not hetkellinen:
            break
        if odotus is not None and time.monotonic() - alku + odotus > TIIVISTYKSEN_AIKARAJA - 60:
            break
        if odotus is not None:
            print(f"  Kaikki mallit epäonnistuivat, odotetaan {odotus} s ja yritetään uudelleen "
                  f"({kierros + 2}/{len(ODOTUKSET) + 1})…")
            time.sleep(odotus)
    if paras:
        GEMINI_INFO["malli"] = paras[0]
        print(f"  käytetty malli: {paras[0]} (suppea, {len(paras[1]['jutut'])} juttua)")
        return paras[1]
    raise RuntimeError(f"Tiivistys epäonnistui kaikilla malleilla. Viimeisin virhe: {viimeisin}")


def yhdista_arviot(polku, tulos, uutiset):
    """Tekee klikkiarvioista vertailukelpoisia. Sama otsikko arvioidaan useassa ajossa
    (ja usein eri malleilla); klikkiotsikoksi se lasketaan vasta, kun yli puolet
    arvioista on sitä mieltä. Mittari lasketaan kaikista vuorokauden otsikoista."""
    try:
        muisti = json.loads(polku.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        muisti = {}
    nyt = datetime.now(HKI)
    leima = nyt.isoformat(timespec="minutes")
    arviot = tulos.get("arviot")
    if not isinstance(arviot, dict):
        arviot = {}
    klikit, tyypit = [], {}
    for i, u in enumerate(uutiset):
        k = u["linkki"] or u["otsikko"]
        m = muisti.get(k)
        if not m or m["o"] != u["otsikko"]:          # uusi tai muutettu otsikko: alusta
            m = {"o": u["otsikko"], "m": u["lahde"], "e": leima, "n": 0, "k": 0, "t": {}}
        arvio = str(arviot.get(str(i), "")).strip().lower()
        if arvio == "ok" or arvio in TYYPIT:
            m["n"] += 1
            if arvio != "ok":
                m["k"] += 1
                m["t"][arvio] = m["t"].get(arvio, 0) + 1
        if m["n"]:
            muisti[k] = m
            if m["k"] * 2 > m["n"]:
                klikit.append(i)
                tyypit[str(i)] = max(m["t"], key=m["t"].get)
    nykyiset = {u["linkki"] or u["otsikko"] for u in uutiset}
    raja = (nyt - timedelta(hours=48)).isoformat(timespec="minutes")
    muisti = {k: m for k, m in muisti.items() if m["e"] >= raja or k in nykyiset}
    raja = (nyt - timedelta(hours=24)).isoformat(timespec="minutes")
    mittari = {}
    for k, m in muisti.items():
        if m["e"] >= raja or k in nykyiset:
            nk = mittari.setdefault(m["m"], [0, 0])
            nk[0] += 1
            nk[1] += m["k"] * 2 > m["n"]
    polku.parent.mkdir(parents=True, exist_ok=True)
    polku.write_text(json.dumps(muisti, ensure_ascii=False), encoding="utf-8")
    tulos.pop("arviot", None)
    tulos.update(klikkiotsikot=klikit, klikkityypit=tyypit, mittari=mittari)
    print(f"  Klikkiarviot: {len(arviot)}/{len(uutiset)} otsikkoa, klikkiotsikoita {len(klikit)}")
    return tulos


# Näitä aiheita ei nosteta leikkimieliseksi "päivän pahimmaksi".
VAKAVA_RE = re.compile(r"kuol|surm|murh|tappo|tapet|henkiri|menehty|hukku|onnettomu|turma|kolari|"
                       r"uhri|loukkaan|raiska|hyväksikäyt|pahoinpi|puuko|ammu|väkival|itsemur|"
                       r"syöpä|syövä|sairau|hautaj|katastrof|tulipal|terror", re.I)


def sopiva_pahin(tulos, uutiset):
    """Palauttaa päivän pahimman klikkiotsikon tai {}, jos aihe on vakava."""
    p = tulos.get("pahin")
    if not isinstance(p, dict) or not isinstance(p.get("id"), int) or not 0 <= p["id"] < len(uutiset):
        return {}
    u = uutiset[p["id"]]
    teksti = " ".join(str(x or "") for x in (u["otsikko"], u.get("kuvaus"), p.get("mista")))
    if VAKAVA_RE.search(teksti) or p["id"] not in tulos.get("klikkiotsikot", []):
        return {}
    return p


def pura_json(teksti):
    teksti = teksti.strip()
    teksti = re.sub(r"^```(?:json)?\s*|\s*```$", "", teksti)
    try:
        return json.loads(teksti)
    except json.JSONDecodeError:
        alku, loppu = teksti.find("{"), teksti.rfind("}")
        if alku >= 0 and loppu > alku:
            return json.loads(teksti[alku:loppu + 1])
        raise


# --- HTML-sivu ---------------------------------------------------------------

CSS = """
:root{--bg:#f6f5f2;--card:#fff;--ink:#1c1c1e;--muted:#6b6b70;--line:#e4e2dd;
--accent:#0b6e4f;--warn:#b54708;--warnbg:#fff4e5;--bar:#ecebe7;--new:#1d4ed8;--newbg:#e6edff;
--cheap:#2f9e6b;--mid:#c9a227;--onacc:#fff;--l-u:#1d4ed8;--l-p:#7a3fb8;--l-t:#7d5700;--l-s:#446b00;--l-k:#a3307a;--l-tt:#0b6b85;--l-v:#b3245a}
@media(prefers-color-scheme:dark){:root:not([data-theme=light]){--bg:#141416;--card:#1e1e21;--ink:#ececee;
--muted:#9a9aa1;--line:#2c2c30;--accent:#4cc39a;--warn:#f5a35c;--warnbg:#3a2a1a;--bar:#2a2a2e;
--new:#8fb0ff;--newbg:#1c2640;--cheap:#4cc39a;--mid:#e0bd4a;--onacc:#06251a;--l-u:#8fb0ff;--l-p:#c8a4f4;--l-t:#e0bd4a;--l-s:#a9d466;--l-k:#f39bd0;--l-tt:#63cbe0;--l-v:#ff9ab8}}
:root[data-theme=dark]{--bg:#141416;--card:#1e1e21;--ink:#ececee;
--muted:#9a9aa1;--line:#2c2c30;--accent:#4cc39a;--warn:#f5a35c;--warnbg:#3a2a1a;--bar:#2a2a2e;
--new:#8fb0ff;--newbg:#1c2640;--cheap:#4cc39a;--mid:#e0bd4a;--onacc:#06251a;--l-u:#8fb0ff;--l-p:#c8a4f4;--l-t:#e0bd4a;--l-s:#a9d466;--l-k:#f39bd0;--l-tt:#63cbe0;--l-v:#ff9ab8}
[hidden]{display:none!important}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);
font:16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif}
a{color:inherit}
body{overflow-x:hidden}main{zoom:var(--z,1);max-width:720px;margin:0 auto;padding:max(24px,env(safe-area-inset-top)) 16px 64px}
h1{font-size:28px;margin:0 0 4px}.paiva{color:var(--muted);margin:0 0 10px}
.tyokalut{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:18px}
.tyokalut.jarjestetty{margin-bottom:10px}
.lisaa-paneeli{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:6px;background:var(--card);
border:1px solid var(--line);border-radius:12px;padding:10px;margin:0 0 16px}
.lisaa-paneeli .nappi{text-align:left}
#lisaa-napit.aktiivinen::after{content:"•";color:var(--accent);margin-left:4px;font-weight:700}
.laatikko{background:var(--card);border:1px solid var(--line);border-radius:12px;
padding:16px 18px;margin-bottom:16px}
.laatikko h3{font-size:15px;margin:0 0 12px;display:flex;justify-content:space-between;
align-items:center;gap:8px}
.mittari{display:grid;grid-template-columns:auto 1fr auto;gap:8px 10px;align-items:center;font-size:14px}
.palkki{height:10px;background:var(--bar);border-radius:5px;overflow:hidden}
.palkki i{display:block;height:100%;background:var(--warn);border-radius:5px}
.luku{color:var(--muted);font-variant-numeric:tabular-nums;text-align:right}
.selite{font-size:12px;color:var(--muted);margin:10px 0 0}
.nappi{border:1px solid var(--line);background:var(--card);color:var(--ink);text-decoration:none;
border-radius:8px;padding:7px 12px;font-size:14px;cursor:pointer;display:inline-block}
.nappi.on{background:var(--accent);border-color:var(--accent);color:var(--onacc)}
.linkkinappi{background:none;border:0;color:var(--muted);font-size:12px;cursor:pointer;
padding:0;text-decoration:underline}
.pieni{font-size:12px;padding:4px 9px}
select{padding:6px 8px;border:1px solid var(--line);border-radius:8px;background:var(--bg);
color:var(--ink);font-size:14px;max-width:60%}
/* sää */
.saa-nyt{display:flex;align-items:center;gap:14px;margin-bottom:12px}
.saa-ikoni{font-size:44px;line-height:1}
.saa-lampo{font-size:34px;font-weight:600;line-height:1}
.saa-teksti{font-size:14px;color:var(--muted)}
.saa-lomake{display:flex;gap:6px;flex-wrap:wrap}
.saa-lomake input{flex:1;min-width:140px;padding:8px 10px;border:1px solid var(--line);
border-radius:8px;background:var(--bg);color:var(--ink);font-size:15px}
.saa-osio{border-top:1px solid var(--line);padding-top:12px;margin-top:14px}
.saa-osio>h4{margin:0 0 10px!important}
.paikat{margin-bottom:6px}.chip.on{background:var(--accent);border-color:var(--accent);color:var(--onacc)}
.saa-as{background:var(--bg);border-radius:10px;padding:10px 12px;margin:10px 0}
.arvot{display:grid;grid-template-columns:repeat(auto-fill,minmax(140px,1fr));gap:8px}
.arvot>div{background:var(--bg);border-radius:8px;padding:8px 10px;display:flex;flex-direction:column}
.arvot span{font-size:12px;color:var(--muted)}.arvot b{font-size:17px;font-weight:600}
.arvot small{font-size:12px;color:var(--muted)}
.nuoli{display:inline-block;font-weight:700;line-height:1}
.iso-teksti{font-size:16px;font-weight:600;margin:0 0 10px}
.ok{color:var(--accent);margin:0 0 6px;font-size:15px}
.varoitus{border-left:5px solid var(--vari);background:var(--bg);border-radius:8px;padding:8px 12px;margin-bottom:8px;
display:flex;flex-direction:column;gap:3px;font-size:14px}
.varoitus small{color:var(--muted);font-size:12px}
.merkki{font-size:12px;font-weight:700}
.minuutit{display:flex;gap:4px;align-items:flex-end;height:70px}
.minuutit div{flex:1;display:flex;flex-direction:column;justify-content:flex-end;height:100%;text-align:center}
.minuutit i{display:block;background:#3b82f6;border-radius:3px 3px 0 0;min-height:2px}
.minuutit small{font-size:10px;color:var(--muted)}
.tunnit{display:flex;overflow-x:auto;gap:2px;padding-bottom:6px;scroll-snap-type:x proximity;-webkit-overflow-scrolling:touch}
.tunnit>div{flex:none;width:54px;display:flex;flex-direction:column;align-items:center;gap:1px;padding:6px 2px;
border-radius:8px;background:var(--bg);scroll-snap-align:start;font-size:13px}
.tunnit>div.uusi-pv{border-left:2px solid var(--accent)}
.tunnit small{font-size:11px;color:var(--muted);white-space:nowrap}.tunnit .ti{font-size:20px}
.tunnit .sade-pros{color:#3b82f6}
.kayra{width:100%;height:auto;display:block}
.k-viiva{fill:none;stroke:var(--warn);stroke-width:2.5;stroke-linejoin:round}
.k-sade{fill:#3b82f6;opacity:.55}.k-nolla{stroke:var(--muted);stroke-dasharray:4 4}
.k-yo{stroke:var(--line);stroke-width:1}
.k-akseli{font-size:17px;fill:var(--muted);text-anchor:middle}.k-arvo{font-size:17px;font-weight:600;fill:var(--ink);text-anchor:middle}
.paivat{display:flex;flex-direction:column;gap:2px}
.pv-rivi{display:grid;grid-template-columns:72px 26px 32px 1fr 32px 74px 64px;align-items:center;gap:6px;font-size:14px;
padding:4px 0;border-bottom:1px solid var(--line)}
.pv-rivi .pv{font-size:13px}.pv-rivi .ti{font-size:18px}.pv-rivi .min{color:var(--muted);text-align:right}
.vali{position:relative;height:6px;background:var(--bar);border-radius:3px}
.vali i{position:absolute;top:0;bottom:0;border-radius:3px;background:linear-gradient(90deg,#3b82f6,var(--warn))}
.pv-sade{font-size:12px;color:#3b82f6;text-align:right}.pv-sade small{color:var(--muted)}
.pv-tuuli{font-size:12px;text-align:right}.pv-tuuli small{color:var(--muted)}
@media(max-width:480px){.pv-rivi{grid-template-columns:66px 22px 30px 1fr 30px 60px;font-size:13px}.pv-tuuli{display:none}}
.aqi{width:48px;height:48px;border-radius:50%;display:flex;align-items:center;justify-content:center;color:#fff;
font-weight:700;font-size:18px;flex:none}
.siite{display:grid;grid-template-columns:auto auto 1fr;gap:6px 12px;align-items:baseline;font-size:14px}
.siite small{color:var(--muted);font-size:12px}
.kp{display:flex;gap:3px;align-items:flex-end;height:90px;overflow-x:auto}
.kp>div{flex:1;min-width:26px;display:flex;flex-direction:column;justify-content:flex-end;height:100%;text-align:center}
.kp>div.paiva{opacity:.45}.kp i{display:block;border-radius:3px 3px 0 0;min-height:2px}
.kp small{font-size:10px;color:var(--muted)}
.tutka{height:320px;border-radius:10px;overflow:hidden;background:var(--bar);zoom:calc(1/var(--z,1))}
.tutka-ohj{display:flex;gap:8px;align-items:center;margin-top:8px;font-size:14px}
.tutka-ohj input{flex:1}
/* sähkö */
.sahko-nyt{font-size:26px;font-weight:600;line-height:1.1}
.sahko-nyt small{font-size:13px;font-weight:400;color:var(--muted)}
.kaavio{display:flex;align-items:flex-end;gap:2px;height:80px;margin:12px 0 4px}
.kaavio i{flex:1;background:var(--cheap);border-radius:2px 2px 0 0;min-height:2px;position:relative}
.kaavio i.k{background:var(--mid)}.kaavio i.x{background:var(--warn)}
.kaavio i.nyt{outline:2px solid var(--ink);outline-offset:1px}
.akseli{display:flex;justify-content:space-between;font-size:11px;color:var(--muted)}
.sahko-tiedot{font-size:13px;color:var(--muted);margin-top:8px}
/* paikalliset */
.paik li{margin-bottom:6px;font-size:15px}.paik ul{margin:0;padding-left:18px}
.paik time{color:var(--muted);font-size:12px;margin-right:6px}
.paik a{text-decoration:none}.paik a:hover{text-decoration:underline}
/* suodattimet */
.suodattimet{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:16px}
.suodattimet button{border:1px solid var(--line);background:var(--card);color:var(--ink);
border-radius:999px;padding:6px 12px;font-size:14px;cursor:pointer}
.suodattimet button.on{background:var(--accent);border-color:var(--accent);color:var(--onacc)}
.suodattimet button.piilota.on{background:var(--ink);border-color:var(--ink);color:var(--bg)}
/* kortit */
article{touch-action:pan-y;background:var(--card);border:1px solid var(--line);border-radius:12px;
margin-bottom:12px;overflow:hidden;transition:opacity .2s}
article.luettu{opacity:.55}
article .sisus{padding:14px 16px}
article .ylaosa{display:flex;gap:12px;align-items:flex-start}
article .ylaosa>div{flex:1;min-width:0}
article .peukku{width:84px;height:84px;object-fit:cover;border-radius:8px;flex:none;background:var(--bar)}
article h2{font-size:17px;margin:0 0 6px;line-height:1.3}
article h2 a{text-decoration:none}article h2 a:hover{text-decoration:underline}
article p{margin:0 0 10px}
.meta{display:flex;flex-wrap:wrap;gap:6px 8px;align-items:center;font-size:13px;color:var(--muted);margin-bottom:8px}
.tag{border:1px solid var(--line);border-radius:6px;padding:1px 7px}
.uusi{background:var(--newbg);color:var(--new);border-color:transparent;font-weight:600}
.vs{background:var(--warnbg);border-radius:8px;padding:8px 10px;margin-bottom:10px;font-size:14px}
.vs .lbl{display:block;font-size:11px;font-weight:600;letter-spacing:.04em;
text-transform:uppercase;color:var(--warn);margin-bottom:2px}
.vs .alkup{color:var(--ink);font-style:italic}
.oikea{display:block;font-size:11px;font-weight:600;letter-spacing:.04em;
text-transform:uppercase;color:var(--accent);margin-bottom:2px}
.linkit{display:flex;flex-wrap:wrap;gap:6px}
.linkit a{font-size:13px;text-decoration:none;border:1px solid var(--line);border-radius:999px;
padding:4px 10px;background:var(--bg)}
.linkit a:hover{border-color:var(--accent)}
article.paa{border:2px solid var(--accent)}
article.paa .iso{display:block;width:100%;aspect-ratio:2/1;object-fit:cover;background:var(--bar)}
article.paa h2{font-size:22px}
.paa-lbl{display:inline-block;background:var(--accent);color:var(--onacc);font-size:11px;font-weight:700;
letter-spacing:.05em;text-transform:uppercase;border-radius:6px;padding:2px 8px}
.tyhja{color:var(--muted);text-align:center;padding:24px 0;display:none}
.arkisto-lista a{display:block;padding:10px 0;border-bottom:1px solid var(--line);text-decoration:none}
#haku{width:100%;padding:10px 12px;border:1px solid var(--line);border-radius:10px;
background:var(--card);color:var(--ink);font-size:15px;margin-bottom:16px}
.laatikko h4{font-size:13px;margin:16px 0 8px;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
.as-rivi{display:flex;justify-content:space-between;align-items:center;margin-bottom:10px;font-size:14px}
.seg{display:flex;gap:4px;align-items:center}#as-koko{min-width:48px;text-align:center;font-size:13px}
.chipit{display:flex;flex-wrap:wrap;gap:6px}
.chip{border:1px solid var(--line);background:var(--bg);color:var(--ink);border-radius:999px;
padding:5px 11px;font-size:13px;cursor:pointer}
.chip.fav{background:var(--newbg);color:var(--new);border-color:transparent;font-weight:600}
.chip.pois{opacity:.55;text-decoration:line-through}
.chip.on{border-color:var(--accent)}
/* --- tiiviimpi yläosa ja kortit --- */
h1{font-size:24px;margin:0}.paiva{font-size:14px;margin:0 0 10px}
.tyokalut{flex-wrap:nowrap;overflow-x:auto;scrollbar-width:none;margin:0 -16px 10px;padding:0 16px}
.tyokalut::-webkit-scrollbar,.suodattimet::-webkit-scrollbar{display:none}
.lyh{display:none}.tyokalut .lyh{display:inline}.tyokalut #nayta-mittari .nimi{display:none}
.tyokalut .nappi{flex:none;white-space:nowrap;padding:7px 8px;font-size:13.5px}
.tyokalut #paivita .nimi,.tyokalut #avaa-haku .nimi,.tyokalut #lisaa-napit .nimi{display:none}
.tyokalut #lisaa-napit{position:sticky;right:0;font-weight:700}
.katsaus{padding:12px 14px;margin-bottom:12px;font-size:15px}
.katsaus.lyhyt>span{display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:3;overflow:hidden}
.katsaus.lyhyt>span[hidden]{display:none!important}.katsaus .linkkinappi{display:block;margin-top:4px;font-size:13px}
.suodattimet{flex-wrap:nowrap;overflow-x:auto;scrollbar-width:none;position:sticky;top:0;z-index:10;background:var(--bg);
margin:0 -16px 8px;padding:8px 16px}
.suodattimet button{flex:none;white-space:nowrap}.suodattimet button.piilota.on{order:-1}
article{border-left:4px solid var(--lv,var(--muted))}article.paa{border-width:1px 1px 1px 4px;border-color:var(--line) var(--line) var(--line) var(--lv)}
article[data-l="Kotimaa"]{--lv:var(--accent)}article[data-l="Ulkomaat"]{--lv:var(--l-u)}article[data-l="Politiikka"]{--lv:var(--l-p)}
article[data-l="Talous"]{--lv:var(--l-t)}article[data-l="Urheilu"]{--lv:var(--l-s)}article[data-l="Kulttuuri"]{--lv:var(--l-k)}
article[data-l="Tiede ja teknologia"]{--lv:var(--l-tt)}article[data-l="Viihde"]{--lv:var(--l-v)}
.luokka{color:var(--lv,var(--muted));font-weight:700}
article .ylaosa{display:flow-root}article .peukku{float:right;margin:2px 0 6px 12px}
article p{margin:0 0 8px;font-size:15px}
.vs{padding:6px 9px;margin-bottom:8px;font-size:13px;line-height:1.4}.vs b{color:var(--warn);font-weight:600}
.kl{font-size:13px;margin-top:8px}.kl summary{color:var(--muted)}.kl ul{margin:6px 0 0;padding-left:16px}
.kl li{margin-bottom:5px}.kl a{text-decoration:none}.kl small{color:var(--muted)}
#mittari,#tila,#tarinat,#tapahtuu,#paik,#sahko{scroll-margin-top:60px}
@media(min-width:700px){.tyokalut,.suodattimet{flex-wrap:wrap}}
body.tiivis article .kl{display:none}body.tiivis article.auki .kl{display:block}
body.tiivis article .kuva,body.tiivis article .iso,body.tiivis article .peukku,
body.tiivis article p.teksti,body.tiivis article .tausta,body.tiivis article .linkit,
body.tiivis article .aiemmin,body.tiivis article .vs{display:none!important}
body.tiivis article.auki p.teksti:not([hidden]),body.tiivis article.auki .linkit,body.tiivis article.auki .aiemmin{display:block!important}
body.tiivis article.auki .linkit{display:flex!important}
body.tiivis.taustat article.auki .tausta{display:block!important}
body.tiivis article.auki .vs{display:block!important}
body.tiivis article{margin-bottom:6px;cursor:pointer}body.tiivis article .sisus{padding:9px 12px}
body.tiivis article h2,body.tiivis article.paa h2{font-size:15px;margin:0}
body.tiivis article .meta{margin-bottom:3px;font-size:12px}
body.tiivis article .ylaosa>div{position:relative;padding-right:18px}
body.tiivis article .ylaosa>div::after,body.tiivis article.paa .sisus h2::after{content:"▾";position:absolute;right:0;top:0;color:var(--muted)}
body.tiivis article.paa .sisus h2{position:relative;padding-right:18px}
body.tiivis article.auki .ylaosa>div::after,body.tiivis article.paa.auki .sisus h2::after{content:"▴"}
body.tiivis article.paa{border-width:1px 1px 1px 4px}
body.tiivis article.auki h2,body.tiivis article.paa.auki h2{margin-bottom:6px}
.uusi-kooste{position:sticky;top:56px;z-index:20;margin-bottom:10px;text-align:center}
.uusi-kooste .nappi{box-shadow:0 4px 14px rgba(0,0,0,.18)}
.muutokset{list-style:none;padding:0;margin:0}.muutokset li{padding:8px 0;border-bottom:1px solid var(--line);font-size:14px}
.muutokset .ennen{color:var(--muted);text-decoration:line-through;text-decoration-color:var(--warn)}
.muutokset .jalkeen a{text-decoration:none}
.selitykset{font-size:13px;color:var(--muted);margin-top:6px}.selitykset ul{margin:6px 0 0;padding-left:18px}
.pahin{background:var(--warnbg);border-radius:8px;padding:10px 12px;margin-top:14px;font-size:14px}
.pahin .lbl{display:block;font-size:11px;font-weight:600;letter-spacing:.04em;text-transform:uppercase;
color:var(--warn);margin-bottom:4px}
.pahin a{font-style:italic;text-decoration:none}.pahin p{margin:6px 0 0;color:var(--muted)}
.spark{display:flex;align-items:flex-end;gap:3px;height:22px}
.spark i{flex:1;background:var(--warn);border-radius:2px 2px 0 0;opacity:.8}
.spark i.tyhja-pv{background:var(--bar);height:2px}
.aiemmin{margin-top:12px;border-top:1px solid var(--line);padding-top:10px;font-size:14px}
.aiemmin>span{font-size:11px;font-weight:600;letter-spacing:.04em;text-transform:uppercase;color:var(--muted)}
.aiemmin ul{margin:6px 0 0;padding-left:18px}.aiemmin li{margin-bottom:4px}
.aiemmin time{color:var(--muted);font-size:12px;margin-right:6px}
.aiemmin a{text-decoration:none}.aiemmin a:hover{text-decoration:underline}
.muut summary{font-weight:600;font-size:15px}.muut ul{list-style:none;margin:0;padding:0}
.muut li{display:flex;gap:10px;padding:8px 0;border-top:1px solid var(--line);font-size:14px;line-height:1.35}
.muut time{color:var(--muted);font-size:12px;flex:none;width:36px;padding-top:2px}
.muut a{text-decoration:none}.muut a:hover{text-decoration:underline}
.muut small{display:block;color:var(--muted);font-size:12px;margin-top:2px}
.liikenne li{font-size:14px}.liikenne span{color:var(--muted);font-size:13px}
.tausta{display:none;font-size:14px;color:var(--muted);margin:-4px 0 10px}
body.taustat .tausta{display:block}
.tarina{margin-bottom:14px}.tarina ol{list-style:none;margin:6px 0 0;padding:0 0 0 12px;border-left:2px solid var(--line)}
.tarina li{font-size:14px;margin-bottom:5px}.tarina li.nyt{font-weight:600}
.tarina time{color:var(--muted);font-size:12px;margin-right:6px;font-weight:400}
.tarina a{text-decoration:none}.tarina a:hover{text-decoration:underline}
.tilarivit{display:grid;grid-template-columns:auto 1fr;gap:6px 14px;font-size:14px;margin-bottom:10px}
.tilarivit span{color:var(--muted)}.tilarivit b{font-weight:600}
.tilasyotteet{grid-template-columns:auto 1fr auto}.tilasyotteet span:nth-child(3n+2){color:var(--muted);font-size:13px}
.huono{color:var(--warn)!important;font-size:14px}
.tausta b{color:var(--ink);font-weight:600}.tausta .ai{font-size:11px}
.oikeasti{margin-top:8px;padding-top:8px;border-top:1px dashed var(--warn);font-size:14px}
.lbl2{display:block;font-size:11px;font-weight:600;letter-spacing:.04em;text-transform:uppercase;
color:var(--accent);margin-bottom:2px}
footer{font-size:12px;color:var(--muted);text-align:center;margin-top:24px}
"""

JS = r"""
const ls={get(k){try{return localStorage.getItem(k)}catch(e){return null}},
set(k,v){try{localStorage.setItem(k,v)}catch(e){}}};
const jget=(k,d)=>{try{return JSON.parse(ls.get(k))??d}catch(e){return d}};
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const avaimet=a=>a.dataset.k.split(' ');
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const pvm=d=>{const [y,m,p]=d.split('-');return `${+p}.${+m}.`};
const data=id=>{const e=document.getElementById(id);return e?JSON.parse(e.textContent):null};

// --- Asetukset (tallentuvat vain tähän selaimeen) ---
const AS={teema:ls.get('uk_teema')||'auto',zoom:+(ls.get('uk_zoom')||1),
aiheet:jget('uk_aiheet',{}),pois:new Set(jget('uk_mediat_pois',[])),selko:ls.get('uk_selko')==='1'};
function sovellaSelko(){$$('.selko').forEach(x=>{x.hidden=!AS.selko;const t=x.previousElementSibling;
if(t&&t.classList.contains('tiiv'))t.hidden=AS.selko})}
sovellaSelko();

// --- Suodatus: luokka, piilotetut aiheet ja mediat, luetut, haku ---
let luokka='Kaikki',piilota=jget('uk_piilota',false),haku='';
const luetut=new Set(jget('uk_luetut',[]));
function jarjesta(){const ank=$('#kortit');if(!ank)return;const k=$$('#kortit article');
const v=x=>AS.aiheet[x.dataset.l]==='fav'?0:1;k.sort((a,b)=>v(a)-v(b)||(+a.dataset.i)-(+b.dataset.i));
k.forEach(x=>ank.appendChild(x))}
function paivita(){let n=0;const q=haku.toLowerCase();
$$('article').forEach(a=>{const m=a.dataset.m.split('|');
const nak=(luokka==='Kaikki'||a.dataset.l===luokka)&&AS.aiheet[a.dataset.l]!=='pois'
&&m.some(x=>!AS.pois.has(x))&&!(piilota&&a.classList.contains('luettu'))
&&(!q||a.textContent.toLowerCase().includes(q));
a.style.display=nak?'':'none';if(nak)n++});
let mn=0;$$('#muut li').forEach(l=>{const nak=!AS.pois.has(l.dataset.m)&&(!q||l.textContent.toLowerCase().includes(q));
l.style.display=nak?'':'none';if(nak)mn++});
const mu=$('#muut');if(mu){$('#muut-n').textContent=mn;mu.hidden=!mn;if(q&&mn){if(!mu.open){mu.open=true;mu.dataset.haku='1'}}
else if(mu.dataset.haku){mu.open=false;delete mu.dataset.haku}}
const t=$('.tyhja');if(t)t.style.display=n||(q&&mn)?'none':'block';
const p=$('.piilota');if(p)p.classList.toggle('on',piilota);
$$('.suodattimet button[data-l]').forEach(b=>b.hidden=AS.aiheet[b.dataset.l]==='pois')}
$$('.suodattimet button[data-l]').forEach(b=>b.onclick=()=>{luokka=b.dataset.l;
$$('.suodattimet button[data-l]').forEach(x=>x.classList.toggle('on',x===b));paivita()});
const pb=$('.piilota');if(pb)pb.onclick=()=>{piilota=!piilota;ls.set('uk_piilota',JSON.stringify(piilota));paivita();
if(piilota)pb.parentNode.scrollTo({left:0,behavior:'smooth'})};

// --- Luetut: linkin avaaminen tai pyyhkäisy merkitsee jutun luetuksi ---
function merkitse(a,luettu){avaimet(a).forEach(k=>luettu?luetut.add(k):luetut.delete(k));
ls.set('uk_luetut',JSON.stringify([...luetut].slice(-1500)));a.classList.toggle('luettu',luettu)}
$$('article').forEach(a=>{if(avaimet(a).some(k=>luetut.has(k)))a.classList.add('luettu');
a.querySelectorAll('a').forEach(l=>l.addEventListener('click',()=>{merkitse(a,true);setTimeout(paivita,400)}));
let x0=null,y0=0,dx=0,vaaka=false;
a.addEventListener('touchstart',e=>{const t=e.touches[0];x0=t.clientX;y0=t.clientY;dx=0;vaaka=false;
a.style.transition='none'},{passive:true});
a.addEventListener('touchmove',e=>{if(x0===null)return;const t=e.touches[0];dx=t.clientX-x0;
if(!vaaka&&Math.abs(dx)>12&&Math.abs(dx)>Math.abs(t.clientY-y0)*1.5)vaaka=true;
if(vaaka)a.style.transform=`translateX(${dx}px)`},{passive:true});
a.addEventListener('touchend',()=>{a.style.transition='transform .2s';
if(vaaka&&Math.abs(dx)>90){merkitse(a,!a.classList.contains('luettu'));
a.style.transform=`translateX(${dx>0?110:-110}%)`;
setTimeout(()=>{a.style.transition='none';a.style.transform='';paivita()},220)}
else a.style.transform='';x0=null});});

// --- Uusi-merkinnät: juttu on uusi, jos siinä on linkki, jota et ole ennen nähnyt ---
(()=>{const raw=ls.get('uk_nahdyt');const nahdyt=new Set(raw?JSON.parse(raw):[]);const kaikki=[];let uusia=0;
$$('article').forEach(a=>{const k=avaimet(a);kaikki.push(...k);
if(raw&&k.some(x=>!nahdyt.has(x))){uusia++;a.querySelector('.meta').insertAdjacentHTML('afterbegin',
'<span class="tag uusi">Uusi</span>')}});
if(uusia)$('.paiva').insertAdjacentText('beforeend',` · ${uusia} uutta`);
const tallenna=()=>ls.set('uk_nahdyt',JSON.stringify([...new Set([...nahdyt,...kaikki])].slice(-1500)));
addEventListener('pagehide',tallenna);
document.addEventListener('visibilitychange',()=>{if(document.hidden)tallenna()});})();
jarjesta();paivita();

// --- Asetuspaneeli ---
(()=>{const el=$('#asetukset'),D=data('asetus-data');if(!el||!D)return;const root=document.documentElement;
function sovella(){if(AS.teema==='auto')delete root.dataset.theme;else root.dataset.theme=AS.teema;
root.style.setProperty('--z',AS.zoom)}
function piirra(){el.querySelectorAll('[data-selko]').forEach(b=>b.classList.toggle('on',(b.dataset.selko==='1')===AS.selko));
el.querySelectorAll('[data-teema]').forEach(b=>b.classList.toggle('on',b.dataset.teema===AS.teema));
$('#as-koko').textContent=Math.round(AS.zoom*100)+' %';
$('#as-aiheet').innerHTML=D.luokat.map(l=>{const t=AS.aiheet[l]||'';
return `<button class="chip ${t}" data-a="${esc(l)}">${t==='fav'?'⭐ ':t==='pois'?'🚫 ':''}${esc(l)}</button>`}).join('');
$('#as-mediat').innerHTML=D.mediat.map(m=>{const pois=AS.pois.has(m);
return `<button class="chip ${pois?'pois':'on'}" data-m="${esc(m)}">${pois?'🚫 ':'✓ '}${esc(m)}</button>`}).join('');
el.querySelectorAll('[data-a]').forEach(b=>b.onclick=()=>{const l=b.dataset.a,t=AS.aiheet[l]||'';
const s={'':'fav',fav:'pois',pois:''}[t];if(s)AS.aiheet[l]=s;else delete AS.aiheet[l];
ls.set('uk_aiheet',JSON.stringify(AS.aiheet));jarjesta();paivita();piirra()});
el.querySelectorAll('[data-m]').forEach(b=>b.onclick=()=>{const m=b.dataset.m;
AS.pois.has(m)?AS.pois.delete(m):AS.pois.add(m);ls.set('uk_mediat_pois',JSON.stringify([...AS.pois]));paivita();piirra()})}
el.querySelectorAll('[data-selko]').forEach(b=>b.onclick=()=>{AS.selko=b.dataset.selko==='1';
ls.set('uk_selko',AS.selko?'1':'0');sovellaSelko();piirra()});
el.querySelectorAll('[data-teema]').forEach(b=>b.onclick=()=>{AS.teema=b.dataset.teema;ls.set('uk_teema',AS.teema);sovella();piirra()});
$('#as-pienempi').onclick=()=>{AS.zoom=Math.max(.8,+(AS.zoom-.1).toFixed(1));ls.set('uk_zoom',AS.zoom);sovella();piirra()};
$('#as-isompi').onclick=()=>{AS.zoom=Math.min(1.6,+(AS.zoom+.1).toFixed(1));ls.set('uk_zoom',AS.zoom);sovella();piirra()};
const avaa=$('#avaa-asetukset');if(avaa)avaa.onclick=()=>{el.hidden=!el.hidden;if(!el.hidden)el.scrollIntoView({behavior:'smooth',block:'start'})};
$('#sulje-asetukset').onclick=()=>{el.hidden=true};
sovella();piirra()})();

// --- Haku: tämän päivän jutut ja arkisto ---
(()=>{const i=$('#haku'),out=$('#hakutulokset');if(!i)return;let D=null,ajastin;
const sivulla=new Set($$('article a,#muut a').map(a=>a.getAttribute('href')));
i.addEventListener('input',()=>{clearTimeout(ajastin);ajastin=setTimeout(async()=>{haku=i.value.trim();paivita();
const q=haku.toLowerCase();if(q.length<3){out.hidden=true;return}
if(!D){try{D=await(await fetch(i.dataset.src)).json()}catch(e){D=[]}}
const os=D.filter(r=>!sivulla.has(r.l)&&(r.o+' '+r.t).toLowerCase().includes(q)).slice(0,15);
out.hidden=false;out.innerHTML=`<h3>Arkistosta (${os.length})</h3>`+(os.length?'<ul>'+os.map(r=>
`<li><time>${pvm(r.p)}</time><a href="${esc(r.l)}" target="_blank" rel="noopener">${esc(r.o)}</a></li>`).join('')+'</ul>'
:'<p class="selite">Ei osumia arkistossa.</p>')},250)})})();

// --- Kuuntele: koko kooste tai viisi tärkeintä ---
(()=>{const bs=[$('#kuuntele'),$('#top5')].filter(Boolean);if(!bs.length)return;
if(!('speechSynthesis' in window)){bs.forEach(b=>b.remove());return}
const s=speechSynthesis;const lepo=new Map(bs.map(b=>[b,b.textContent]));
const nollaa=()=>bs.forEach(b=>{b.textContent=lepo.get(b)});
const nakyvat=()=>$$('article').filter(a=>a.style.display!=='none');
const naky=sel=>[...document.querySelectorAll(sel)].filter(x=>!x.hidden).map(x=>x.textContent).join(' ');
const teksti=a=>a.querySelector('h2').textContent+'. '+[...a.querySelectorAll('p.teksti')].filter(x=>!x.hidden).map(x=>x.textContent).join(' ');
bs.forEach(b=>b.onclick=()=>{if(s.speaking||s.pending){s.cancel();nollaa();return}
const osat=b.id==='top5'?['Päivän viisi tärkeintä uutista.',...nakyvat().slice(0,5).map(teksti)]
:[naky('.katsaus>span'),...nakyvat().map(teksti)];
const v=s.getVoices().find(v=>(v.lang||'').toLowerCase().startsWith('fi'));
osat.forEach((t,i)=>{const u=new SpeechSynthesisUtterance(t);u.lang='fi-FI';if(v)u.voice=v;
if(i===osat.length-1)u.onend=nollaa;s.speak(u)});b.textContent='⏹ Lopeta'});
s.getVoices();})();

// --- Asenna sovellukseksi ---
(()=>{let ev=null;const b=$('#asenna');if(!b)return;
addEventListener('beforeinstallprompt',e=>{e.preventDefault();ev=e;b.hidden=false});
b.onclick=async()=>{if(!ev)return;ev.prompt();await ev.userChoice;ev=null;b.hidden=true};
if('serviceWorker' in navigator&&document.body.dataset.sw)navigator.serviceWorker.register(document.body.dataset.sw).catch(()=>{});})();

// --- Pörssisähkö ---
(()=>{const el=$('#sahko'),D=data('sahko-data');if(!el||!D)return;
const f=new Intl.DateTimeFormat('sv-SE',{timeZone:'Europe/Helsinki',year:'numeric',month:'2-digit',day:'2-digit',hour:'2-digit',hour12:false});
const osa=Object.fromEntries(f.formatToParts(new Date()).map(p=>[p.type,p.value]));
const tanaan=`${osa.year}-${osa.month}-${osa.day}`,tunti=+osa.hour%24;
const huom=new Date(Date.parse(tanaan+'T12:00:00Z')+864e5).toISOString().slice(0,10);
const pv=[[tanaan,'Tänään'],[huom,'Huomenna']].filter(([d])=>D[d]);
if(!pv.length){el.remove();const b=$('#nayta-sahko');if(b)b.remove();return}
const fmt=x=>x.toFixed(1).replace('.',',');
let valittu=pv[0][0];
function piirra(){const h=D[valittu];const ok=h.map((p,i)=>[p,i]).filter(([p])=>p!==null);
const max=Math.max(1,...ok.map(([p])=>p));const ka=ok.reduce((s,[p])=>s+p,0)/ok.length;
const min=ok.reduce((a,b)=>b[0]<a[0]?b:a),mx=ok.reduce((a,b)=>b[0]>a[0]?b:a);
const onTanaan=valittu===tanaan&&h[tunti]!==null;
const nappi=pv.length>1?pv.map(([d,n])=>`<button class="nappi pieni ${d===valittu?'on':''}" data-d="${d}">${n}</button>`).join(' '):'';
el.innerHTML=`<h3><span>⚡ Pörssisähkö</span><span>${nappi}</span></h3>
${onTanaan?`<div class="sahko-nyt">${fmt(h[tunti])} <small>c/kWh nyt</small></div>`:`<div class="sahko-nyt">${fmt(ka)} <small>c/kWh keskihinta</small></div>`}
<div class="kaavio">${h.map((p,i)=>p===null?'<i style="height:0"></i>':
`<i class="${p<5?'':p<15?'k':'x'} ${onTanaan&&i===tunti?'nyt':''}" style="height:${Math.max(2,Math.max(0,p)/max*100)}%" title="klo ${i}: ${fmt(p)} c"></i>`).join('')}</div>
<div class="akseli"><span>0</span><span>6</span><span>12</span><span>18</span><span>23</span></div>
<div class="sahko-tiedot">Halvin klo ${min[1]} (${fmt(min[0])} c) · Kallein klo ${mx[1]} (${fmt(mx[0])} c) · Keskihinta ${fmt(ka)} c</div>
<p class="selite">Tuntikeskiarvot, c/kWh sis. alv. Huomisen hinnat julkaistaan yleensä iltapäivällä.</p>`;
el.querySelectorAll('button[data-d]').forEach(b=>b.onclick=()=>{valittu=b.dataset.d;piirra()})}
piirra()})();

// --- Lähiuutiset ja liikennetiedotteet ---
(()=>{const el=$('#paik'),D=data('paik-data')||{},L=data('liikenne-data')||[];if(!el)return;
const alueet=Object.keys(D).sort((a,b)=>a.localeCompare(b,'fi'));let alue=ls.get('uk_alue');
const VARTALO={'Uusimaa':'Uudenmaa','Lappi':'Lapin','Satakunta':'Satakunn','Varsinais-Suomi':'Varsinais-Suom','Keski-Suomi':'Keski-Suom'};
const km=(a,b,c,d)=>{const r=Math.PI/180,x=Math.sin((c-a)*r/2)**2+Math.cos(a*r)*Math.cos(c*r)*Math.sin((d-b)*r/2)**2;return 12742*Math.asin(Math.sqrt(x))};
const klo=a=>a?new Date(a).toLocaleTimeString('fi-FI',{hour:'2-digit',minute:'2-digit',timeZone:'Europe/Helsinki'}):'';
function lahella(x){const v=alue&&(VARTALO[alue]||alue);
if(v&&x.al.some(n=>n.startsWith(alue)||n.startsWith(v)))return true;
const p=jget('uk_paikka',null);return !!(p&&x.p&&km(p.lat,p.lon,x.p[1],x.p[0])<50)}
function piirra(){const opt=alueet.map(a=>`<option ${a===alue?'selected':''}>${esc(a)}</option>`).join('');
const lista=alue&&D[alue]?'<ul>'+D[alue].map(u=>`<li><time>${klo(u.a)}</time><a href="${esc(u.l)}" target="_blank" rel="noopener">${esc(u.o)}</a></li>`).join('')+'</ul>'
:'<p class="selite">Valitse maakunta, niin näet Ylen alueuutiset ja alueen liikennetiedotteet. Valinta tallentuu vain tähän selaimeen.</p>';
const lt=L.filter(lahella).slice(0,8);
const liik=(alue||jget('uk_paikka',null))?`<h4>🚧 Liikennetiedotteet</h4>`+(lt.length?'<ul class="liikenne">'+lt.map(x=>
`<li><b>${esc(x.o)}</b>${x.t?`<br><span>${esc(x.t)}</span>`:''}</li>`).join('')+'</ul>'
:'<p class="selite">Ei voimassa olevia liikennetiedotteita alueella.</p>')+'<p class="selite">Lähde: Fintraffic / Digitraffic</p>':'';
el.innerHTML=`<h3><span>📍 Lähiuutiset</span><select><option value="">Valitse maakunta</option>${opt}</select></h3>${lista}${liik}`;
el.querySelector('select').onchange=e=>{alue=e.target.value;ls.set('uk_alue',alue);piirra()}}
piirra()})();

// --- Sää (Open-Meteo, Ilmatieteen laitos, NOAA, RainViewer). Asetukset ja paikat tallentuvat vain tähän selaimeen. ---
const WMO={0:['☀️','Selkeää'],1:['🌤️','Enimmäkseen selkeää'],2:['⛅','Puolipilvistä'],
3:['☁️','Pilvistä'],45:['🌫️','Sumua'],48:['🌫️','Huurresumua'],51:['🌦️','Heikkoa tihkua'],
53:['🌦️','Tihkusadetta'],55:['🌧️','Voimakasta tihkua'],56:['🌧️','Jäätävää tihkua'],
57:['🌧️','Jäätävää tihkua'],61:['🌦️','Heikkoa sadetta'],63:['🌧️','Sadetta'],
65:['🌧️','Voimakasta sadetta'],66:['🌧️','Jäätävää sadetta'],67:['🌧️','Jäätävää sadetta'],
71:['🌨️','Heikkoa lumisadetta'],73:['🌨️','Lumisadetta'],75:['❄️','Runsasta lumisadetta'],
77:['🌨️','Lumijyväsiä'],80:['🌦️','Sadekuuroja'],81:['🌧️','Sadekuuroja'],
82:['⛈️','Rankkoja kuuroja'],85:['🌨️','Lumikuuroja'],86:['❄️','Runsaita lumikuuroja'],
95:['⛈️','Ukkosta'],96:['⛈️','Ukkosta ja raetta'],99:['⛈️','Ukkosta ja raetta']};
const YO={0:'🌙',1:'🌙',2:'☁️'};
const ikoni=(k,paiva=1)=>(!paiva&&YO[k])||(WMO[k]||['🌡️'])[0];
const PV=['su','ma','ti','ke','to','pe','la'];
const SAA_OSIOT=[['nyt','Nyt'],['varoitukset','Säävaroitukset'],['sade','Sade seuraavat 2 h'],
['liukkaus','Liukkausarvio'],['tunnit','Tuntiennuste 48 h'],['kayra','Lämpötilakäyrä'],
['paivat','Päiväennuste 16 pv'],['aurinko','Aurinko ja valo'],['talvi','Lumi'],['ilma','Ilmanlaatu'],
['siitepoly','Siitepöly'],['revontulet','Revontulet'],['tutka','Sadetutka']];
const VAR=data('varoitukset-data')||[],KP=data('kp-data')||[];
const saa=$('#saa');
let SA=Object.assign({tuuli:'ms',piilo:[]},jget('uk_saa_as',{}));
const tallSA=()=>ls.set('uk_saa_as',JSON.stringify(SA));
function paikat(){let l=jget('uk_paikat',null);if(!l){const p=jget('uk_paikka',null);l=p?[p]:[];ls.set('uk_paikat',JSON.stringify(l))}return l}
const r0=x=>Math.round(x),r1=x=>(Math.round(x*10)/10).toString().replace('.',',');
const tuuli=v=>SA.tuuli==='kmh'?`${r0(v*3.6)} km/h`:`${r0(v)} m/s`;
const ILM=['P','KO','I','KA','E','LO','L','LU'];
const ilmansuunta=d=>ILM[Math.round(((d%360)+360)%360/45)%8];
const nuoli=d=>`<span class="nuoli" style="transform:rotate(${d}deg)" title="${ilmansuunta(d)}">↓</span>`;
const klo=s=>s.slice(11,16).replace(':','.');
const pvNimi=s=>{const d=new Date(s.slice(0,10)+'T12:00:00Z');return `${PV[d.getUTCDay()]} ${d.getUTCDate()}.${d.getUTCMonth()+1}.`};
const kesto=sek=>{const m=Math.round(sek/60);return `${Math.floor(m/60)} h ${m%60} min`};

// Varoitukset: piste monikulmion sisällä
function sisalla(lat,lon,p){let s=false;for(let i=0,j=p.length-1;i<p.length;j=i++){const[yi,xi]=p[i],[yj,xj]=p[j];
if(((yi>lat)!==(yj>lat))&&(lon<(xj-xi)*(lat-yi)/(yj-yi)+xi))s=!s}return s}
function varoituksetPaikalle(p){if(!p)return[];const n=(p.nimi||'').toLowerCase();
return VAR.filter(v=>v.al.some(a=>a.n.toLowerCase()===n||(a.p.length>2&&sisalla(p.lat,p.lon,a.p))))}
const VARIT={yellow:'#f2c200',orange:'#f07c00',red:'#d62828'};
function merkitseVaroitukset(){const b=$('#nayta-saa');if(!b)return;const n=varoituksetPaikalle(jget('uk_paikka',null)).length;
b.querySelector('.merkki')?.remove();if(n)b.insertAdjacentHTML('beforeend',` <span class="merkki">⚠️${n}</span>`)}
merkitseVaroitukset();

// Paikan lisäys
function lomake(virhe){if(!saa)return;const l=paikat();
saa.innerHTML=`<h3><span>🌤 Sää</span>${l.length?'<button class="linkkinappi" id="peru">Peruuta</button>':''}</h3>
<form class="saa-lomake"><input name="p" placeholder="Paikkakunta, esim. Lakiala" autocomplete="off">
<button class="nappi">Lisää</button><button type="button" class="nappi" id="gps">📍 Sijainti</button></form>
${virhe?`<p class="selite">${virhe}</p>`:''}`;
const pe=saa.querySelector('#peru');if(pe)pe.onclick=()=>naytaSaa(jget('uk_paikka',null)||l[0]);
saa.querySelector('form').onsubmit=async ev=>{ev.preventDefault();const n=ev.target.p.value.trim();if(!n)return;
try{const r=await(await fetch('https://geocoding-api.open-meteo.com/v1/search?count=1&language=fi&name='+encodeURIComponent(n))).json();
if(!r.results||!r.results.length)return lomake('Paikkakuntaa ei löytynyt.');
const x=r.results[0];tallennaPaikka({lat:x.latitude,lon:x.longitude,nimi:x.name})}catch(e){lomake('Haku epäonnistui.')}};
saa.querySelector('#gps').onclick=()=>{if(!navigator.geolocation)return lomake('Sijainti ei ole käytettävissä.');
navigator.geolocation.getCurrentPosition(p=>tallennaPaikka({lat:p.coords.latitude,lon:p.coords.longitude,nimi:'Oma sijainti'}),
()=>lomake('Sijaintia ei saatu. Kirjoita paikkakunta.'))};}
function tallennaPaikka(p){const l=paikat().filter(x=>x.nimi!==p.nimi);l.push(p);ls.set('uk_paikat',JSON.stringify(l.slice(-6)));
valitse(p)}
function valitse(p){ls.set('uk_paikka',JSON.stringify(p));merkitseVaroitukset();naytaSaa(p)}

// Liukkausarvio tunneittain
function liukkaus(h,i0){let paras=null;const tulos=[];
for(let i=i0;i<Math.min(i0+24,h.time.length);i++){const t=h.temperature_2m[i],sade=h.rain[i]||0,lumi=h.snowfall[i]||0,k=h.weather_code[i];
let taso=0,syy='';
if([56,57,66,67].includes(k)){taso=3;syy='jäätävää sadetta'}
else if(sade>0.05&&t<=1&&t>=-4){taso=3;syy='vesisade jäätyy maahan'}
else{let markaa=false;for(let j=Math.max(0,i-6);j<i;j++)if((h.rain[j]||0)>0.05&&h.temperature_2m[j]>0.5)markaa=true;
if(markaa&&t<0){taso=2;syy='märät pinnat jäätyvät'}
else if(lumi>0&&t>-1&&t<1.5){taso=2;syy='sohjoa ja märkää lunta'}
else if(t>-1&&t<1&&h.relative_humidity_2m[i]>92){taso=1;syy='lämpötila nollan tuntumassa, kosteaa'}}
if(taso)tulos.push({t:h.time[i],taso,syy})}
return tulos}

// Revontulet
function revontulet(p,h,i0){const vaadittu=Math.max(0.5,Math.min(9,1+(69-p.lat)*0.39));const nyt=Date.now();
const jaksot=KP.filter(r=>Date.parse(r.t)+3*36e5>nyt).slice(0,16).map(r=>{const alku=Date.parse(r.t);
const loc=new Date(alku).toLocaleString('sv-SE',{timeZone:'Europe/Helsinki'}).replace(' ','T').slice(0,13);
const idx=h.time.findIndex(x=>x.slice(0,13)===loc);const pimea=idx>=0?h.is_day[idx]===0:true;const pilvi=idx>=0?h.cloud_cover[idx]:null;
const ero=r.kp-vaadittu;let arvio=ero>=1?'hyvä':ero>=0?'mahdollinen':ero>=-1?'pieni':'epätodennäköinen';
return{alku,loc,kp:r.kp,pimea,pilvi,arvio,taso:ero>=1?3:ero>=0?2:ero>=-1?1:0}});
return{vaadittu,jaksot}}

// Sadetutka (Leaflet + RainViewer), ladataan vain kun osio näkyy
let tutkaKartta=null,tutkaAjastin=null;
function lataaLeaflet(){if(window.L)return Promise.resolve();return new Promise((ok,ei)=>{
const c=document.createElement('link');c.rel='stylesheet';c.href='https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.css';document.head.appendChild(c);
const s=document.createElement('script');s.src='https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.js';s.onload=ok;s.onerror=ei;document.head.appendChild(s)})}
async function tutka(p){const el=$('#tutka');if(!el)return;clearInterval(tutkaAjastin);
try{await lataaLeaflet();const d=await(await fetch('https://api.rainviewer.com/public/weather-maps.json')).json();
const kehykset=(d.radar&&d.radar.past||[]).concat(d.radar&&d.radar.nowcast||[]);if(!kehykset.length)throw 0;
if(tutkaKartta){tutkaKartta.remove();tutkaKartta=null}
const m=L.map(el,{zoomControl:true,attributionControl:true}).setView([p.lat,p.lon],7);tutkaKartta=m;
L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:12,attribution:'© OpenStreetMap'}).addTo(m);
L.circleMarker([p.lat,p.lon],{radius:5,color:'#0b6e4f',fillOpacity:1}).addTo(m);
const kerrokset=kehykset.map(k=>L.tileLayer(`${d.host}${k.path}/256/{z}/{x}/{y}/2/1_1.png`,{opacity:0,maxNativeZoom:7,maxZoom:12,
attribution:'<a href="https://www.rainviewer.com/" target="_blank" rel="noopener">RainViewer</a>'}).addTo(m));
let i=kehykset.length-1;const aika=$('#tutka-aika'),liuku=$('#tutka-liuku'),toista=$('#tutka-toista');
liuku.max=kehykset.length-1;
const nayta=n=>{kerrokset.forEach((k,j)=>k.setOpacity(j===n?.7:0));i=n;liuku.value=n;
const t=new Date(kehykset[n].time*1000);aika.textContent=t.toLocaleTimeString('fi-FI',{hour:'2-digit',minute:'2-digit',timeZone:'Europe/Helsinki'})+(kehykset[n].time*1000>Date.now()?' (ennuste)':'')};
nayta(i);liuku.oninput=()=>{clearInterval(tutkaAjastin);toista.textContent='▶';nayta(+liuku.value)};
toista.onclick=()=>{if(toista.textContent==='⏸'){clearInterval(tutkaAjastin);toista.textContent='▶';return}
toista.textContent='⏸';tutkaAjastin=setInterval(()=>nayta((i+1)%kehykset.length),600)};
setTimeout(()=>m.invalidateSize(),100)}catch(e){el.innerHTML='<p class="selite">Sadetutkaa ei saatu ladattua.</p>'}}

// SVG-käyrä: tuntilämpötila ja sade
function kayra(h,i0){const n=Math.min(48,h.time.length-i0);if(n<2)return'';const W=640,H=200,ala=28,yla=24;
const T=h.temperature_2m.slice(i0,i0+n),S=h.precipitation.slice(i0,i0+n);
const mn=Math.floor(Math.min(...T))-1,mx=Math.ceil(Math.max(...T))+1,smx=Math.max(2,...S);
const x=i=>i*(W/(n-1)),y=t=>yla+(H-ala-yla)*(1-(t-mn)/(mx-mn));
const viiva=T.map((t,i)=>`${i?'L':'M'}${x(i).toFixed(1)},${y(t).toFixed(1)}`).join('');
const palkit=S.map((s,i)=>s>0?`<rect x="${(x(i)-4).toFixed(1)}" y="${(H-ala-(s/smx)*(H-ala-yla)*.6).toFixed(1)}" width="8" height="${((s/smx)*(H-ala-yla)*.6).toFixed(1)}" class="k-sade"/>`:'').join('');
const nolla=mn<0&&mx>0?`<line x1="0" x2="${W}" y1="${y(0)}" y2="${y(0)}" class="k-nolla"/>`:'';
const tekstit=T.map((t,i)=>i%6===0?`<text x="${x(i)}" y="${H-6}" class="k-akseli">${klo(h.time[i0+i])}</text><text x="${x(i)}" y="${y(t)-6}" class="k-arvo">${r0(t)}°</text>`:'').join('');
const kesk=T.map((t,i)=>h.time[i0+i].slice(11,13)==='00'&&i?`<line x1="${x(i)}" x2="${x(i)}" y1="${yla}" y2="${H-ala}" class="k-yo"/>`:'').join('');
return `<svg viewBox="-12 0 ${W+24} ${H}" class="kayra" role="img" aria-label="Lämpötila ja sade 48 tuntia">${kesk}${nolla}${palkit}<path d="${viiva}" class="k-viiva"/>${tekstit}</svg>
<p class="selite">Viiva: lämpötila · palkit: sade (mm/h, suurin ${r1(smx)} mm) · pystyviiva: keskiyö</p>`}

const AQI=[[20,'Hyvä','#2f9e6b'],[40,'Tyydyttävä','#8bbf3f'],[60,'Kohtalainen','#e0bd4a'],[80,'Huono','#f07c00'],[100,'Erittäin huono','#d62828'],[1e9,'Äärimmäisen huono','#7a1f5c']];
const SIITE=[['alder_pollen','Leppä',10,100],['birch_pollen','Koivu',10,100],['grass_pollen','Heinä',10,30],['mugwort_pollen','Pujo',10,30],['ragweed_pollen','Tuoksukki',5,20]];
const taso=(v,a,b)=>v==null?'–':v<1?'ei':v<a?'vähäinen':v<b?'kohtalainen':'runsas';

async function naytaSaa(p){if(!saa)return;if(!p){lomake();return}
saa.innerHTML='<h3>🌤 Sää</h3><p class="selite">Haetaan…</p>';
const u=`https://api.open-meteo.com/v1/forecast?latitude=${p.lat}&longitude=${p.lon}&timezone=auto&wind_speed_unit=ms&past_days=1&forecast_days=16`+
'&current=temperature_2m,apparent_temperature,relative_humidity_2m,dew_point_2m,pressure_msl,cloud_cover,precipitation,weather_code,wind_speed_10m,wind_direction_10m,wind_gusts_10m,is_day'+
'&minutely_15=precipitation&forecast_minutely_15=12'+
'&hourly=temperature_2m,apparent_temperature,relative_humidity_2m,precipitation_probability,precipitation,rain,snowfall,snow_depth,weather_code,cloud_cover,visibility,wind_speed_10m,wind_direction_10m,wind_gusts_10m,uv_index,is_day'+
'&daily=weather_code,temperature_2m_max,temperature_2m_min,apparent_temperature_min,sunrise,sunset,daylight_duration,sunshine_duration,uv_index_max,precipitation_sum,snowfall_sum,precipitation_probability_max,wind_speed_10m_max,wind_gusts_10m_max,wind_direction_10m_dominant';
const ua=`https://air-quality-api.open-meteo.com/v1/air-quality?latitude=${p.lat}&longitude=${p.lon}&timezone=auto&forecast_days=4`+
'&current=european_aqi,pm2_5,pm10,ozone,nitrogen_dioxide,'+SIITE.map(s=>s[0]).join(',')+'&hourly='+SIITE.map(s=>s[0]).join(',');
let d,aq=null;
try{const [r1_,r2_]=await Promise.allSettled([fetch(u).then(r=>{if(!r.ok)throw r.status;return r.json()}),fetch(ua).then(r=>r.ok?r.json():null)]);
if(r1_.status!=='fulfilled')throw r1_.reason;d=r1_.value;aq=r2_.status==='fulfilled'?r2_.value:null}
catch(e){saa.innerHTML=`<h3>🌤 Sää</h3><p class="selite">Säätä ei saatu haettua${e===429?' (palvelu ruuhkautunut, yritä hetken päästä)':''}.</p><button class="nappi pieni" id="uudelleen">Yritä uudelleen</button>`;
saa.querySelector('#uudelleen').onclick=()=>naytaSaa(p);return}
const c=d.current,h=d.hourly,D=d.daily,nytT=c.time.slice(0,13);
let i0=h.time.findIndex(t=>t.slice(0,13)>=nytT);if(i0<0)i0=0;
const t0=D.time.findIndex(t=>t===c.time.slice(0,10));const td=t0<0?0:t0;
const osat={};const nakyy=k=>!SA.piilo.includes(k);
// Nyt
{const [,tx]=WMO[c.weather_code]||['',''];const nak=h.visibility[i0];
osat.nyt=`<div class="saa-nyt"><span class="saa-ikoni">${ikoni(c.weather_code,c.is_day)}</span><div><div class="saa-lampo">${r1(c.temperature_2m)}°</div>
<div class="saa-teksti">${tx} · tuntuu ${r0(c.apparent_temperature)}°</div></div></div>
<div class="arvot"><div><span>Tuuli</span><b>${nuoli(c.wind_direction_10m)} ${tuuli(c.wind_speed_10m)}</b><small>puuskat ${tuuli(c.wind_gusts_10m)} · ${ilmansuunta(c.wind_direction_10m)}</small></div>
<div><span>Kosteus</span><b>${r0(c.relative_humidity_2m)} %</b><small>kastepiste ${r0(c.dew_point_2m)}°</small></div>
<div><span>Ilmanpaine</span><b>${r0(c.pressure_msl)} hPa</b><small>merenpinnan tasolla</small></div>
<div><span>Pilvisyys</span><b>${r0(c.cloud_cover)} %</b><small>${nak!=null?'näkyvyys '+(nak>=10000?'yli 10 km':r1(nak/1000)+' km'):''}</small></div>
<div><span>Sade nyt</span><b>${r1(c.precipitation)} mm</b><small>${h.precipitation_probability[i0]!=null?'todennäk. '+h.precipitation_probability[i0]+' %':''}</small></div>
<div><span>Tänään</span><b>${r0(D.temperature_2m_min[td])}…${r0(D.temperature_2m_max[td])}°</b><small>sade ${r1(D.precipitation_sum[td])} mm</small></div></div>`}
// Varoitukset
{const v=varoituksetPaikalle(p);const fmt=s=>{const t=new Date(s);return t.toLocaleString('fi-FI',{weekday:'short',hour:'2-digit',minute:'2-digit',timeZone:'Europe/Helsinki'})};
osat.varoitukset=v.length?v.map(x=>`<div class="varoitus" style="--vari:${VARIT[x.c]||'#999'}"><b>${esc(x.o)}</b><span>${esc(x.t)}</span>
${x.v?`<small>${esc(x.v)}</small>`:''}<small>${x.a?fmt(x.a):''} – ${x.e?fmt(x.e):''}</small></div>`).join('')
:'<p class="ok">✓ Ei voimassa olevia varoituksia tällä paikalla.</p>';
osat.varoitukset+=`<p class="selite">Lähde: <a href="https://www.ilmatieteenlaitos.fi/varoitukset" target="_blank" rel="noopener">Ilmatieteen laitos</a> · Koko maassa ${VAR.length} varoitusta.</p>`}
// Sade 2 h
{const m=d.minutely_15;if(m&&m.time){let j0=m.time.findIndex(t=>t>=c.time.slice(0,16));if(j0<0)j0=0;
const S=m.precipitation.slice(j0,j0+8),T=m.time.slice(j0,j0+8);const sataa=S[0]>0.02;let teksti;
const muutos=S.findIndex(s=>(s>0.02)!==sataa);
if(S.every(s=>s<=0.02))teksti='Ei sadetta seuraavan kahden tunnin aikana.';
else if(sataa)teksti=muutos>0?`Sade lakkaa noin klo ${klo(T[muutos])}.`:'Sade jatkuu ainakin kaksi tuntia.';
else teksti=`Sade alkaa noin klo ${klo(T[muutos])}.`;
const smx=Math.max(.5,...S);
osat.sade=`<p class="iso-teksti">${teksti}</p><div class="minuutit">${S.map((s,i)=>`<div><i style="height:${Math.max(2,s/smx*100)}%"></i><small>${klo(T[i])}</small></div>`).join('')}</div>
<p class="selite">Sade millimetreinä vartin jaksoissa. Suomessa arvio perustuu tuntiennusteeseen, joten aika on likimääräinen.</p>`}}
// Liukkaus
{const l=liukkaus(h,i0);if(!l.length)osat.liukkaus='<p class="ok">✓ Ei erityistä liukkausriskiä seuraavan vuorokauden aikana.</p>';
else{const mx=Math.max(...l.map(x=>x.taso));const nimi=['','pieni','kohtalainen','suuri'][mx];const ek=l.find(x=>x.taso===mx);
const syyt=[...new Set(l.filter(x=>x.taso===mx).map(x=>x.syy))].join(', ');
osat.liukkaus=`<div class="varoitus" style="--vari:${['','#f2c200','#f07c00','#d62828'][mx]}"><b>Liukkausriski ${nimi} noin klo ${klo(ek.t)} alkaen</b><span>Syy: ${syyt}.</span>
<small>Riskitunteja seuraavan vuorokauden aikana ${l.length}.</small></div>`}
osat.liukkaus+='<p class="selite">Oma arvio sääennusteesta, ei virallinen varoitus. Tarkista viralliset varoitukset yltä.</p>'}
// Tunnit
osat.tunnit=`<div class="tunnit">${h.time.slice(i0,i0+48).map((t,k)=>{const i=i0+k;const keski=t.slice(11,13)==='00';
return `<div class="${keski?'uusi-pv':''}"><small>${keski?pvNimi(t):klo(t)}</small><span class="ti">${ikoni(h.weather_code[i],h.is_day[i])}</span><b>${r0(h.temperature_2m[i])}°</b>
<small class="sade-pros">${h.precipitation_probability[i]??0} %</small><small>${h.precipitation[i]?r1(h.precipitation[i])+' mm':'&nbsp;'}</small>
<small>${nuoli(h.wind_direction_10m[i])} ${SA.tuuli==='kmh'?r0(h.wind_speed_10m[i]*3.6):r0(h.wind_speed_10m[i])}</small></div>`}).join('')}</div>
<p class="selite">Lämpötila · sateen todennäköisyys · sademäärä · tuuli (${SA.tuuli==='kmh'?'km/h':'m/s'}). Vieritä sivulle.</p>`;
// Käyrä
osat.kayra=kayra(h,i0);
// Päivät
{const N=D.time.length;const mn=Math.min(...D.temperature_2m_min.slice(td)),mx=Math.max(...D.temperature_2m_max.slice(td));const lev=Math.max(1,mx-mn);
osat.paivat=`<div class="paivat">${D.time.slice(td).map((t,k)=>{const i=td+k;const a=(D.temperature_2m_min[i]-mn)/lev*100,b=(D.temperature_2m_max[i]-mn)/lev*100;
return `<div class="pv-rivi"><span class="pv">${k===0?'Tänään':pvNimi(t)}</span><span class="ti">${ikoni(D.weather_code[i])}</span>
<span class="min">${r0(D.temperature_2m_min[i])}°</span><span class="vali"><i style="left:${a}%;width:${Math.max(3,b-a)}%"></i></span><span class="max">${r0(D.temperature_2m_max[i])}°</span>
<span class="pv-sade">${D.precipitation_sum[i]>=0.1?r1(D.precipitation_sum[i])+' mm':''}${D.precipitation_probability_max[i]!=null?` <small>${D.precipitation_probability_max[i]} %</small>`:''}</span>
<span class="pv-tuuli">${nuoli(D.wind_direction_10m_dominant[i])} ${SA.tuuli==='kmh'?r0(D.wind_speed_10m_max[i]*3.6):r0(D.wind_speed_10m_max[i])}<small>/${SA.tuuli==='kmh'?r0(D.wind_gusts_10m_max[i]*3.6):r0(D.wind_gusts_10m_max[i])}</small></span></div>`}).join('')}</div>
<p class="selite">Alin ja ylin lämpötila · sademäärä ja suurin todennäköisyys · tuuli/puuskat (${SA.tuuli==='kmh'?'km/h':'m/s'}). Kaukaiset päivät ovat suuntaa antavia.</p>`}
// Aurinko
{const nousu=D.sunrise[td],lasku=D.sunset[td],pit=D.daylight_duration[td],eilen=td>0?D.daylight_duration[td-1]:null,huom=D.daylight_duration[td+1];
const muut=eilen!=null?Math.round((pit-eilen)/60):null;let teksti;
if(pit<60)teksti='Aurinko ei nouse tänään (kaamos).';else if(pit>86000)teksti='Aurinko ei laske tänään (yötön yö).';
else teksti=`Aurinko nousee klo ${klo(nousu)} ja laskee klo ${klo(lasku)}.`;
osat.aurinko=`<p class="iso-teksti">${teksti}</p><div class="arvot"><div><span>Päivän pituus</span><b>${kesto(pit)}</b>
<small>${muut==null?'':muut===0?'sama kuin eilen':(muut>0?'+':'−')+Math.abs(muut)+' min eilisestä'}</small></div>
<div><span>Huomenna</span><b>${huom!=null?kesto(huom):'–'}</b><small>${huom!=null?klo(D.sunrise[td+1])+'–'+klo(D.sunset[td+1]):''}</small></div>
<div><span>Auringonpaistetta</span><b>${kesto(D.sunshine_duration[td]||0)}</b><small>ennuste tänään</small></div>
<div><span>UV-indeksi</span><b>${D.uv_index_max[td]!=null?r1(D.uv_index_max[td]):'–'}</b><small>${D.uv_index_max[td]>=3?'suojaudu keskipäivällä':'ei suojaustarvetta'}</small></div></div>`}
// Lumi
{const lumi=h.snow_depth[i0];const sum3=D.snowfall_sum.slice(td,td+3).reduce((s,x)=>s+(x||0),0);
const paivat=D.time.slice(td,td+7).map((t,k)=>{const v=D.snowfall_sum[td+k]||0;return v>=0.1?`<span class="chip">${k===0?'tänään':pvNimi(t)} ${r1(v)} cm</span>`:''}).join('');
osat.talvi=`<div class="arvot"><div><span>Lumensyvyys</span><b>${lumi!=null?r0(lumi*100)+' cm':'–'}</b><small>mallin arvio</small></div>
<div><span>Lunta tulossa</span><b>${r1(sum3)} cm</b><small>kolmen päivän aikana</small></div>
<div><span>Kylmin tuntuma</span><b>${r0(Math.min(...D.apparent_temperature_min.slice(td,td+3)))}°</b><small>tuntuu kuin, 3 pv</small></div></div>
${paivat?`<div class="chipit" style="margin-top:10px">${paivat}</div>`:'<p class="selite">Ei lumisadetta tiedossa viikon aikana.</p>'}`}
// Ilmanlaatu ja siitepöly
if(aq&&aq.current){const a=aq.current;const ind=a.european_aqi;const lk=AQI.find(x=>ind<x[0])||AQI[AQI.length-1];
osat.ilma=`<div class="saa-nyt"><span class="aqi" style="background:${lk[2]}">${ind!=null?r0(ind):'–'}</span><div><b>${lk[1]}</b><div class="saa-teksti">Eurooppalainen ilmanlaatuindeksi</div></div></div>
<div class="arvot"><div><span>Pienhiukkaset PM2.5</span><b>${r1(a.pm2_5)} µg/m³</b></div><div><span>Hengitettävät PM10</span><b>${r1(a.pm10)} µg/m³</b></div>
<div><span>Otsoni</span><b>${r0(a.ozone)} µg/m³</b></div><div><span>Typpidioksidi</span><b>${r1(a.nitrogen_dioxide)} µg/m³</b></div></div>
<p class="selite">Lähde: Open-Meteo / CAMS-malliennuste, ei mittausasemien tieto.</p>`;
const ah=aq.hourly||{};const rivit=SIITE.filter(([k])=>a[k]!=null||(ah[k]||[]).some(v=>v!=null)).map(([k,n,x,y])=>{const mxv=Math.max(0,...(ah[k]||[]).filter(v=>v!=null));
return `<span>${n}</span><b>${taso(a[k],x,y)}</b><small>nyt ${a[k]!=null?r0(a[k]):'–'} · 4 pv enint. ${r0(mxv)} hiukkasta/m³ (${taso(mxv,x,y)})</small>`});
osat.siitepoly=SIITE.some(([k])=>(a[k]||0)>=1||(ah[k]||[]).some(v=>v>=1))?`<div class="siite">${rivit.join('')}</div><p class="selite">CAMS-malliennuste. Siitepölykausi on Suomessa yleensä maalis–syyskuussa.</p>`
:'<p class="ok">Ei siitepölyä ennusteessa (kausi ei ole käynnissä).</p>'}
else{osat.ilma='<p class="selite">Ilmanlaatutietoja ei saatu.</p>';osat.siitepoly='<p class="selite">Siitepölytietoja ei saatu.</p>'}
// Revontulet
{const rv=revontulet(p,h,i0);const yot=rv.jaksot.filter(j=>j.pimea);
if(!KP.length)osat.revontulet='<p class="selite">Kp-ennustetta ei saatu.</p>';
else{const pis=j=>j.taso-(j.pilvi>70?1.5:0)+j.kp/100;const paras=yot.reduce((a,b)=>!a||pis(b)>pis(a)?b:a,null);
const milloin=j=>new Date(j.alku).toLocaleString('fi-FI',{weekday:'long',hour:'2-digit',minute:'2-digit',timeZone:'Europe/Helsinki'});
const pilviT=j=>j.pilvi==null?'':j.pilvi>70?`, mutta taivas on todennäköisesti pilvessä (${j.pilvi} %)`:`, pilvisyys ${j.pilvi} %`;
const otsikko=!paras?'Ei pimeitä tunteja ennustejaksolla.':paras.taso===3?`Hyvät mahdollisuudet revontulille ${milloin(paras)} alkaen${pilviT(paras)}.`
:paras.taso===2?`Revontulet mahdollisia ${milloin(paras)} alkaen${pilviT(paras)}.`
:paras.taso===1?`Pieni mahdollisuus revontulille ${milloin(paras)} alkaen${pilviT(paras)}.`:'Revontulet ovat epätodennäköisiä lähiöinä tällä leveysasteella.';
osat.revontulet=`<p class="iso-teksti">${otsikko}</p>
<div class="kp">${rv.jaksot.map(j=>`<div class="${j.pimea?'':'paiva'}" title="Kp ${j.kp}"><i style="height:${Math.min(100,j.kp/9*100)}%;background:${['#9a9aa1','#e0bd4a','#4cc39a','#2f9e6b'][j.taso]}"></i>
<small>${new Date(j.alku).toLocaleTimeString('fi-FI',{hour:'2-digit',timeZone:'Europe/Helsinki'})}</small><small>${r1(j.kp)}</small></div>`).join('')}</div>
<p class="selite">Kp-indeksi kolmen tunnin jaksoissa (vaaleat = valoisaa). Tällä leveysasteella (${r1(p.lat)}°) revontulet näkyvät yleensä, kun Kp on vähintään noin ${r1(rv.vaadittu)}. Lähde: NOAA SWPC.</p>`}}
// Tutka
osat.tutka=`<div id="tutka" class="tutka"></div><div class="tutka-ohj"><button class="nappi pieni" id="tutka-toista">▶</button>
<input type="range" id="tutka-liuku" min="0" max="0" value="0"><span id="tutka-aika"></span></div>
<p class="selite">Kahden viimeisen tunnin tutkakuvat. Lähde: RainViewer.</p>`;
// Kokoaminen
const l=paikat();const valittu=p.nimi;
const tabs=l.map((x,k)=>`<button class="chip ${x.nimi===valittu?'on':''}" data-pk="${k}">${esc(x.nimi)}${varoituksetPaikalle(x).length?' ⚠️':''}</button>`).join('');
saa.innerHTML=`<h3><span>🌤 Sää</span><span class="seg"><button class="linkkinappi" id="saa-as">⚙️ Muokkaa</button></span></h3>
<div class="chipit paikat">${tabs}<button class="chip" id="lisaa-paikka">＋ Lisää paikka</button></div>
<div class="saa-as" id="saa-as-paneeli" hidden><h4>Näytettävät osiot</h4><div class="chipit">${SAA_OSIOT.map(([k,n])=>`<button class="chip ${nakyy(k)?'on':'pois'}" data-os="${k}">${nakyy(k)?'✓ ':''}${n}</button>`).join('')}</div>
<div class="as-rivi" style="margin-top:12px"><span>Tuulen yksikkö</span><span class="seg"><button class="nappi pieni ${SA.tuuli==='ms'?'on':''}" data-tu="ms">m/s</button><button class="nappi pieni ${SA.tuuli==='kmh'?'on':''}" data-tu="kmh">km/h</button></span></div>
<h4>Paikat</h4><div class="chipit">${l.map((x,k)=>`<button class="chip" data-poista="${k}">✕ ${esc(x.nimi)}</button>`).join('')}</div>
<p class="selite">Napauta paikkaa poistaaksesi sen. Paikat ja asetukset tallentuvat vain tähän selaimeen.</p></div>
${SAA_OSIOT.filter(([k])=>nakyy(k)&&osat[k]).map(([k,n])=>`<section class="saa-osio" data-o="${k}"><h4>${n}</h4>${osat[k]}</section>`).join('')}
<p class="selite">Sää: Open-Meteo · Päivitetty ${new Date().toLocaleTimeString('fi-FI',{hour:'2-digit',minute:'2-digit'})} · <button class="linkkinappi" id="saa-paivita">Päivitä</button></p>`;
saa.querySelectorAll('[data-pk]').forEach(b=>b.onclick=()=>valitse(l[+b.dataset.pk]));
saa.querySelector('#lisaa-paikka').onclick=()=>lomake();
saa.querySelector('#saa-paivita').onclick=()=>naytaSaa(p);
const pan=saa.querySelector('#saa-as-paneeli');saa.querySelector('#saa-as').onclick=()=>{pan.hidden=!pan.hidden};
saa.querySelectorAll('[data-os]').forEach(b=>b.onclick=()=>{const k=b.dataset.os;SA.piilo=SA.piilo.includes(k)?SA.piilo.filter(x=>x!==k):[...SA.piilo,k];tallSA();naytaSaa(p).then(()=>{const q=$('#saa-as-paneeli');if(q)q.hidden=false})});
saa.querySelectorAll('[data-tu]').forEach(b=>b.onclick=()=>{SA.tuuli=b.dataset.tu;tallSA();naytaSaa(p).then(()=>{const q=$('#saa-as-paneeli');if(q)q.hidden=false})});
saa.querySelectorAll('[data-poista]').forEach(b=>b.onclick=()=>{const uusi=l.filter((_,k)=>k!==+b.dataset.poista);ls.set('uk_paikat',JSON.stringify(uusi));
if(!uusi.length){ls.set('uk_paikka','null');merkitseVaroitukset();lomake();return}
if(!uusi.some(x=>x.nimi===valittu))valitse(uusi[0]);else naytaSaa(p).then(()=>{const q=$('#saa-as-paneeli');if(q)q.hidden=false})});
if(nakyy('tutka'))tutka(p);
const tt=saa.querySelector('.tunnit');if(tt)tt.scrollLeft=0}

// --- Sää- ja sähkönapit: laatikot aukeavat napista, auki-tila muistetaan ---
(()=>{let saaHaettu=false;
function avaa(id,nappi,auki){const el=$('#'+id),b=$('#'+nappi);if(!el||!b)return;
el.hidden=!auki;b.classList.toggle('on',auki);ls.set('uk_auki_'+id,auki?'1':'0');
if(auki&&id==='saa'&&!saaHaettu){saaHaettu=true;const p=jget('uk_paikka',null);p?naytaSaa(p):lomake()}}
[['saa','nayta-saa'],['sahko','nayta-sahko'],['mittari','nayta-mittari'],['paik','nayta-paik'],['tapahtuu','nayta-tapahtuu'],['tarinat','nayta-tarinat'],['tila','nayta-tila']].forEach(([id,n])=>{const b=$('#'+n),el=$('#'+id);if(!b||!el)return;
b.onclick=()=>{avaa(id,n,el.hidden);
if(!el.hidden&&el.getBoundingClientRect().top>innerHeight*.6)el.scrollIntoView({behavior:'smooth',block:'start'})};
if(ls.get('uk_auki_'+id)==='1')avaa(id,n,true)});
const tv=$('#nayta-tiivis');if(tv){const aseta=p=>{document.body.classList.toggle('tiivis',p);tv.classList.toggle('on',p);
ls.set('uk_tiivis',p?'1':'0');if(!p)$$('article.auki').forEach(a=>a.classList.remove('auki'))};
tv.onclick=()=>aseta(!document.body.classList.contains('tiivis'));if(ls.get('uk_tiivis')==='1')aseta(true);
document.addEventListener('click',e=>{if(!document.body.classList.contains('tiivis'))return;const a=e.target.closest('article');
if(!a||e.target.closest('a,button,summary'))return;a.classList.toggle('auki')})}
const pv=$('#paivita');if(pv)pv.onclick=()=>{pv.textContent='⏳';location.reload()};
const ln=$('#lataa-uusi');if(ln)ln.onclick=()=>location.reload();
(()=>{const oma=document.body.dataset.kooste;if(!oma)return;let viimeksi=Date.now();
async function tarkista(){if(document.hidden)return;viimeksi=Date.now();
try{const v=await(await fetch('versio.json?v='+viimeksi,{cache:'no-store'})).json();
if(v.kooste&&Date.parse(v.kooste)>Date.parse(oma)){const u=$('#uusi-kooste');if(u)u.hidden=false}}catch(e){}}
tarkista();setInterval(tarkista,5*60*1000);document.addEventListener('visibilitychange',()=>{if(!document.hidden&&Date.now()-viimeksi>60*1000)tarkista()})})();
const tb=$('#nayta-taustat');if(tb){const aseta=p=>{document.body.classList.toggle('taustat',p);tb.classList.toggle('on',p);
ls.set('uk_taustat',p?'1':'0')};tb.onclick=()=>aseta(!document.body.classList.contains('taustat'));
if(ls.get('uk_taustat')==='1')aseta(true)}})();

// --- Yläosa: haku, lyhennetty katsaus, koosteen ikä ja "eilen"-merkinnät ---
(()=>{const h=$('#haku'),b=$('#avaa-haku');if(h&&b)b.onclick=()=>{h.hidden=!h.hidden;b.classList.toggle('on',!h.hidden);
if(!h.hidden)h.focus();else if(h.value){h.value='';h.dispatchEvent(new Event('input'))}};
const k=$('.katsaus'),ks=k&&[...k.children].find(x=>!x.hidden);
if(ks&&ks.scrollHeight<=ks.clientHeight+2)k.classList.remove('lyhyt');
if(ks&&k.classList.contains('lyhyt')){k.insertAdjacentHTML('beforeend','<button class="linkkinappi" id="koko-katsaus">Näytä koko katsaus</button>');
$('#koko-katsaus').onclick=()=>{const l=k.classList.toggle('lyhyt');$('#koko-katsaus').textContent=l?'Näytä koko katsaus':'Näytä vähemmän'}}
const pv=d=>d.toLocaleDateString('sv-SE',{timeZone:'Europe/Helsinki'}),kl=d=>d.toLocaleTimeString('fi-FI',{hour:'2-digit',minute:'2-digit',timeZone:'Europe/Helsinki'});
function ika(){const nyt=new Date(),eilen=pv(new Date(nyt-864e5));
$$('.aika').forEach(x=>{const d=new Date(x.dataset.t);x.textContent=(pv(d)===pv(nyt)?'':pv(d)===eilen?'eilen ':d.getDate()+'.'+(d.getMonth()+1)+'. ')+'klo '+kl(d)});
const el=$('#ika'),t=document.body.dataset.kooste;if(!el||!t)return;const m=Math.max(0,Math.round((nyt-new Date(t))/6e4));
el.textContent='Päivitetty '+(m<2?'juuri nyt':m<60?m+' min sitten':m<1440?Math.floor(m/60)+' h sitten':Math.floor(m/1440)+' pv sitten')}
ika();setInterval(ika,6e4)})();

// --- Työkalurivi: kiinnitetyt napit näkyvät, muut ⋯ Lisää -valikossa ---
(()=>{const rivi=$('.tyokalut'),pan=$('#lisaa-paneeli'),lisaa=$('#lisaa-napit');if(!rivi||!pan||!lisaa)return;
const OLETUS=['paivita','avaa-haku','nayta-tiivis','nayta-saa','nayta-mittari'];
const napit=[...rivi.children].filter(b=>b.id&&b.id!=='lisaa-napit');
if(!ls.get('uk_napit_haku')){const k=jget('uk_napit',null);if(k&&!k.includes('avaa-haku'))ls.set('uk_napit',JSON.stringify([...k,'avaa-haku']));ls.set('uk_napit_haku','1')}
const nimi=b=>b.dataset.nimi||b.textContent.replace(/\s+/g,' ').trim();
function jarjesta(){const kiinni=jget('uk_napit',OLETUS);
napit.forEach(b=>{if(kiinni.includes(b.id))rivi.insertBefore(b,lisaa);else pan.appendChild(b)});
// kiinnitetyt asetettuun järjestykseen
kiinni.forEach(id=>{const b=document.getElementById(id);if(b&&b.parentNode===rivi)rivi.insertBefore(b,lisaa)});
lisaa.hidden=![...pan.children].some(b=>!b.hidden);rivi.classList.add('jarjestetty');merkki()}
function merkki(){lisaa.classList.toggle('aktiivinen',[...pan.children].some(b=>b.classList.contains('on')))}
lisaa.onclick=()=>{pan.hidden=!pan.hidden;lisaa.classList.toggle('on',!pan.hidden)};
pan.addEventListener('click',e=>{const b=e.target.closest('button,a');if(!b)return;
setTimeout(()=>{merkki();if(b.id!=='avaa-asetukset'){pan.hidden=true;lisaa.classList.remove('on')}},0)});
new MutationObserver(merkki).observe(pan,{subtree:true,attributes:true,attributeFilter:['class']});
const as=$('#as-napit');
function piirraAs(){if(!as)return;const kiinni=jget('uk_napit',OLETUS);
as.innerHTML=napit.filter(b=>b.id!=='asenna').map(b=>`<button class="chip ${kiinni.includes(b.id)?'on':''}" data-nappi="${b.id}">${kiinni.includes(b.id)?'📌 ':''}${esc(nimi(b))}</button>`).join('')+
`<button class="chip" data-nappi-oletus="1">↺ Oletukset</button>`;
as.querySelectorAll('[data-nappi]').forEach(c=>c.onclick=()=>{let k=jget('uk_napit',OLETUS);const id=c.dataset.nappi;
k=k.includes(id)?k.filter(x=>x!==id):[...k,id];ls.set('uk_napit',JSON.stringify(k));jarjesta();piirraAs()});
as.querySelector('[data-nappi-oletus]').onclick=()=>{ls.set('uk_napit',JSON.stringify(OLETUS));jarjesta();piirraAs()}}
jarjesta();piirraAs()})();
"""

ALKUSKRIPTI = ("<script>try{const t=localStorage.getItem('uk_teema');if(t&&t!=='auto')"
               "document.documentElement.dataset.theme=t;const z=localStorage.getItem('uk_zoom');"
               "if(z)document.documentElement.style.setProperty('--z',z)}catch(e){}</script>")

LUOKAT = ["Kotimaa", "Ulkomaat", "Politiikka", "Talous", "Urheilu", "Kulttuuri",
          "Tiede ja teknologia", "Viihde", "Muut"]


TYYPIT = {
    "arvoitus": ("🧩", "Arvoitus", "piilottaa asian (”tämä”, ”näin”, ”et usko”)"),
    "liioittelu": ("📢", "Liioittelu", "yliampuvat sanat (”järkyttävä”, ”kaikki”)"),
    "tunne": ("😱", "Tunnekoukku", "pelko, raivo tai kauhistelu"),
    "sitaatti": ("💬", "Irrallinen sitaatti", "lainaus ilman asiayhteyttä"),
    "kysymys": ("❓", "Kysymys", "kysyy jotain, mihin juttu ei vastaa"),
    "katso": ("👀", "Katso kuvat", "”katso kuvat / video”"),
    "lista": ("🔢", "Lista", "”5 syytä…”"),
    "puhuttelu": ("👉", "Puhuttelu", "puhuttelee lukijaa (”tarkista heti”)"),
    "muu": ("❔", "Muu", "muu klikkikeino"),
}


KAYNNISTYKSET = {"ketju": "automaattisesti edellisestä ajosta", "ajastus": "GitHubin oma ajastus", "kasin": "käsin"}


def klikkimittari(uutiset, klikit, mittari=None):
    """Laskee kunkin median klikkiotsikoiden osuuden. mittari = {media: [n, k]}, jos
    vuorokauden arviot on jo yhdistetty."""
    tilasto = {m: tuple(nk) for m, nk in (mittari or {}).items()}
    if not tilasto:
        for i, u in enumerate(uutiset):
            kaikki, klikki = tilasto.get(u["lahde"], (0, 0))
            tilasto[u["lahde"]] = (kaikki + 1, klikki + (i in klikit))
    rivit = sorted(tilasto.items(), key=lambda kv: (-kv[1][1] / kv[1][0], kv[0]))
    return [(nimi, k, n, round(100 * k / n)) for nimi, (n, k) in rivit]


def json_skripti(tunnus, data):
    teksti = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    return f'<script type="application/json" id="{tunnus}">{teksti}</script>'


def klo(iso):
    t = lue_aika(iso)
    return f"{t.astimezone(HKI):%H.%M}" if t else ""


def tee_html(tulos, uutiset, maakunnat=None, sahko=None, juuri="", arkistoitu=None,
             tiivistetty=None, historia=None, liikenne=None, urheilu=None, tilatiedot=None,
             varoitukset=None, kp=None, otsikkomuutokset=None):
    """juuri = suhteellinen polku sivuston juureen ('' etusivulle, '../' arkistolle).
    arkistoitu = päivämääräteksti, jos sivu on arkistokopio."""
    e = html.escape
    jutut = sorted(tulos.get("jutut", []),
                   key=lambda j: (-int(j.get("tarkeys", 0) or 0), -len(j.get("uutiset", []))))[:ENINTAAN_KORTTEJA]
    klikit = {i for i in tulos.get("klikkiotsikot", []) if isinstance(i, int)}
    t = datetime.now(HKI)
    kooste = tiivistetty or t      # koosteen ikä lasketaan tiivistyksestä, ei sivun rakentamisesta
    nyt = f"{t.day}.{t.month}.{t.year} klo {t:%H.%M}"
    tanaan = t.date().isoformat()
    VK = ["ma", "ti", "ke", "to", "pe", "la", "su"]

    # Klikkimittari, päivän pahin ja viikon trendi
    mittari = "".join(
        f'<span>{e(nimi)}</span><div class="palkki"><i style="width:{pros}%"></i></div>'
        f'<span class="luku">{pros} % <small>({k}/{n})</small></span>'
        for nimi, k, n, pros in klikkimittari(uutiset, klikit, tulos.get("mittari")))
    pahin_html = ""
    pahin = sopiva_pahin(tulos, uutiset)
    if isinstance(pahin, dict) and isinstance(pahin.get("id"), int) and 0 <= pahin["id"] < len(uutiset):
        u = uutiset[pahin["id"]]
        oikea = next((j for j in jutut if pahin["id"] in j.get("uutiset", [])), None)
        if oikea:
            sisalto = f'<b>{e(oikea.get("otsikko",""))}</b> {e(oikea.get("tiivistelma",""))}'
        elif pahin.get("mista"):
            sisalto = e(pahin["mista"])
        elif u.get("kuvaus"):
            sisalto = f'{e(u["kuvaus"][:300])} <small>(median oma ingressi)</small>'
        else:
            sisalto = "Otsikosta tai ingressistä ei selviä, mistä jutussa on kyse."
        oikea_html = f'<div class="oikeasti"><span class="lbl2">Mistä oikeasti on kyse</span>{sisalto}</div>'
        pahin_html = (f'<div class="pahin"><span class="lbl">🏆 Päivän pahin klikkiotsikko · {e(u["lahde"])}</span>'
                      f'<a href="{e(u["linkki"])}" target="_blank" rel="noopener">”{e(u["otsikko"])}”</a>'
                      f'{oikea_html}'
                      f'{"<p>" + e(pahin.get("miksi", "")) + "</p>" if pahin.get("miksi") else ""}</div>')
    tyypit_html = ""
    kt = tulos.get("klikkityypit") or {}
    if isinstance(kt, dict) and kt:
        yht, per_media = {}, {}
        for k, tyyppi in kt.items():
            try:
                i = int(k)
            except (TypeError, ValueError):
                continue
            if not (0 <= i < len(uutiset)) or i not in klikit:
                continue
            tyyppi = tyyppi if tyyppi in TYYPIT else "muu"
            yht[tyyppi] = yht.get(tyyppi, 0) + 1
            pm = per_media.setdefault(uutiset[i]["lahde"], {})
            pm[tyyppi] = pm.get(tyyppi, 0) + 1
        if yht:
            mx = max(yht.values())
            rivit = "".join(
                f'<span>{TYYPIT[t][0]} {e(TYYPIT[t][1])}</span><div class="palkki"><i style="width:{round(100*n/mx)}%"></i></div>'
                f'<span class="luku">{n}</span>' for t, n in sorted(yht.items(), key=lambda kv: -kv[1]))
            suosikit = " · ".join(
                f'{e(m)}: {TYYPIT[max(d, key=d.get)][0]} {e(TYYPIT[max(d, key=d.get)][1].lower())}'
                for m, d in sorted(per_media.items(), key=lambda kv: -sum(kv[1].values())))
            tyypit_html = (f'<h4>Klikkiotsikkotyypit</h4><div class="mittari">{rivit}</div>'
                           f'<p class="selite">Median yleisin tyyppi: {suosikit}</p>'
                           f'<details class="selitykset"><summary>Mitä tyypit tarkoittavat?</summary><ul>' +
                           "".join(f'<li>{v[0]} <b>{e(v[1])}</b>: {e(v[2])}</li>' for v in TYYPIT.values()) +
                           '</ul></details>')
    muutokset_html = ""
    if otsikkomuutokset:
        rivit = "".join(
            f'<li><span class="selite">{e(m["lahde"])} · klo {klo(m["aika"])}</span>'
            f'<div class="ennen">”{e(m["ennen"])}”</div><div class="jalkeen">→ <a href="{e(m["linkki"])}" target="_blank" '
            f'rel="noopener">”{e(m["jalkeen"])}”</a></div></li>'
            for m in sorted(otsikkomuutokset, key=lambda m: m["aika"], reverse=True)[:12])
        muutokset_html = (f'<h4>Otsikko muuttui ({len(otsikkomuutokset)})</h4><ul class="muutokset">{rivit}</ul>'
                          f'<p class="selite">Media vaihtoi jutun otsikkoa julkaisun jälkeen. Seurataan kerran tunnissa, viimeiset 24 tuntia.</p>')
    paivat, trendi = viikon_trendi(historia, tanaan) if historia else ([], [])
    trendi_html = ""
    if trendi:
        rivit = "".join(
            f'<span>{e(s)}</span><div class="spark">' +
            "".join(f'<i style="height:{max(2, a)}%" title="{int(d[8:])}.{int(d[5:7])}.: {a} %"></i>'
                    if a is not None else '<i class="tyhja-pv"></i>' for a, d in zip(arvot, paivat)) +
            f'</div><span class="luku">ka {ka} %</span>' for s, arvot, ka in trendi)
        trendi_html = (f'<h4>Trendi, {len(paivat)} päivää</h4><div class="mittari">{rivit}</div>'
                       f'<p class="selite">Vanhin päivä vasemmalla, tänään oikealla.</p>')

    kortit = []
    for nro, j in enumerate(jutut):
        idt = [i for i in j.get("uutiset", []) if isinstance(i, int) and 0 <= i < len(uutiset)]
        if not idt:
            continue
        paa = not kortit
        paalinkki = paa_linkki(j, uutiset, klikit)
        # Yksi nappi mediaa kohti (vie median tuoreimpaan juttuun); kaikki jutut avautuvat listana
        per_media = {}
        for i in idt:
            if uutiset[i]["linkki"]:
                per_media.setdefault(uutiset[i]["lahde"], []).append(i)
        linkit = "".join(
            f'<a href="{e(uutiset[il[0]]["linkki"])}" target="_blank" rel="noopener">{e(m)} ↗</a>'
            for m, il in list(per_media.items())[:4 if len(per_media) > 5 else 5])
        kaikki_lahteet = ""
        if len(idt) > len(per_media) or len(per_media) > 5:
            kaikki_lahteet = (f'<details class="kl"><summary>Kaikki {len(idt)} juttua</summary><ul>' + "".join(
                f'<li><a href="{e(uutiset[i]["linkki"])}" target="_blank" rel="noopener">{e(uutiset[i]["otsikko"])}</a>'
                f' <small>{e(m)}</small></li>' for m, il in per_media.items() for i in il) + "</ul></details>")
        kuva = next((uutiset[i]["kuva"] for i in idt if uutiset[i].get("kuva")), "")

        def img(cls):
            return (f'<img class="{cls}" src="{e(kuva)}" alt="" loading="lazy" '
                    f'referrerpolicy="no-referrer" onerror="this.remove()">') if kuva else ""
        klikki_id = next((i for i in idt if i in klikit), None)
        vs = ""
        if klikki_id is not None:
            u = uutiset[klikki_id]
            vs = (f'<div class="vs">🎣 <b>{e(u["lahde"])}:</b> '
                  f'<span class="alkup">”{e(u["otsikko"])}”</span></div>')
        ajat = [uutiset[i]["aika"] for i in idt if uutiset[i]["aika"]]
        aika = ""
        if ajat:
            a = max(ajat).astimezone(HKI)
            aika = f'<span class="aika" data-t="{a.isoformat()}">{"eilen " if a.date() < t.date() else ""}klo {a:%H.%M}</span>'
        n = len(per_media) or 1
        meta = (f'<div class="meta">{"<span class=paa-lbl>Pääuutinen</span>" if paa else ""}'
                f'<span class="luokka">{e(j.get("luokka","Muut"))}</span>{aika}'
                f'{f"<span>{n} mediaa</span>" if n > 1 else ""}</div>')
        otsikko = (f'<h2><a href="{e(paalinkki)}" target="_blank" rel="noopener">'
                   f'{e(j.get("otsikko",""))}</a></h2>')
        teksti = f'<p class="teksti tiiv">{e(j.get("tiivistelma",""))}</p>'
        if j.get("selko"):
            teksti += f'<p class="teksti selko" hidden>{e(j["selko"])}</p>'
        if j.get("tausta"):
            teksti += (f'<p class="tausta"><b>Miksi tämä on uutinen?</b> {e(j["tausta"])}'
                       f' <span class="ai">(tekoälyn taustatieto)</span></p>')
        aiemmin = liittyvat(j, historia, tanaan) if historia else []
        aiemmin_html = ("<div class=aiemmin><span>Aiemmin aiheesta</span><ul>" + "".join(
            f'<li><time>{VK[datetime.fromisoformat(d).weekday()]} {int(d[8:])}.{int(d[5:7])}.</time>'
            f'<a href="{e(h["l"])}" target="_blank" rel="noopener">{e(h["o"])}</a></li>'
            for d, h in aiemmin) + "</ul></div>") if aiemmin else ""
        avaimet = " ".join(e(uutiset[i]["linkki"] or uutiset[i]["otsikko"]).replace(" ", "_") for i in idt)
        mediat = e("|".join(dict.fromkeys(uutiset[i]["lahde"] for i in idt)))
        if paa:
            runko = (f'{img("iso")}<div class="sisus">{meta}{otsikko}{teksti}{vs}'
                     f'<div class="linkit">{linkit}</div>{kaikki_lahteet}{aiemmin_html}</div>')
        else:
            runko = (f'<div class="sisus">{meta}<div class="ylaosa"><div>{img("peukku")}{otsikko}{teksti}</div></div>'
                     f'{vs}<div class="linkit">{linkit}</div>{kaikki_lahteet}{aiemmin_html}</div>')
        kortit.append(f'<article class="{"paa" if paa else ""}" data-l="{e(j.get("luokka","Muut"))}" '
                      f'data-i="{nro}" data-m="{mediat}" data-k="{avaimet}">{runko}</article>')

    kaytetyt = {i for j in jutut for i in j.get("uutiset", []) if isinstance(i, int)}
    muut = sorted(((i, u) for i, u in enumerate(uutiset) if i not in kaytetyt),
                  key=lambda iu: iu[1]["aika"].timestamp() if iu[1].get("aika") else 0, reverse=True)
    muut_html = ""
    if muut:
        rivit = "".join(
            f'<li data-m="{e(u["lahde"])}"><time>{klo(u["aika"].isoformat()) if u.get("aika") else ""}</time>'
            f'<div><a href="{e(u["linkki"])}" target="_blank" rel="noopener">{e(u["otsikko"])}</a>'
            f'<small>{e(u["lahde"])}{" · 🎣 klikkiotsikko" if i in klikit else ""}</small></div></li>' for i, u in muut)
        muut_html = (f'<details class="laatikko muut" id="muut"><summary>📰 Muut otsikot '
                     f'(<span id="muut-n">{len(muut)}</span>)</summary>'
                     f'<p class="selite">Uutiset, joita ei tiivistetty. Median omat otsikot, uusin ensin{"" if arkistoitu else f", haettu klo {t:%H.%M}"}.</p>'
                     f'<ul>{rivit}</ul></details>')

    luokat = sorted({j.get("luokka", "Muut") for j in jutut},
                    key=lambda l: LUOKAT.index(l) if l in LUOKAT else 99)
    napit = "".join(f'<button data-l="{e(l)}">{e(l)}</button>' for l in luokat)
    lahteet = list(dict.fromkeys(u["lahde"] for u in uutiset))
    kaikki_luokat = LUOKAT + [l for l in luokat if l not in LUOKAT]

    if arkistoitu:
        otsake = (f'<p class="paiva">Arkistoitu kooste {e(arkistoitu)}</p>'
                  f'<div class="tyokalut"><a class="nappi" href="{juuri}">← Tuorein kooste</a>'
                  f'<a class="nappi" href="{juuri}arkisto/">Arkisto</a></div>')
    else:
        sanoja = sum(len((j.get("otsikko", "") + " " + j.get("tiivistelma", "")).split()) for j in jutut)
        otsake = (f'<p class="paiva"><span id="ika">Päivitetty {"" if kooste.date() == t.date() else f"{kooste.day}.{kooste.month}. "}klo {kooste:%H.%M}</span> · {len(jutut)} juttua'
                  f' · {max(1, round(sanoja / 200))} min</p>'
                  f'<div class="uusi-kooste" id="uusi-kooste" hidden><button class="nappi on" id="lataa-uusi">🆕 Uusi kooste saatavilla – päivitä</button></div>'
                  f'<div class="tyokalut"><button class="nappi" id="paivita" aria-label="Päivitä">🔄<span class="nimi"> Päivitä</span></button>'
                  f'<button class="nappi" id="avaa-haku" aria-label="Hae">🔍<span class="nimi"> Haku</span></button>'
                  f'<button class="nappi" id="nayta-tiivis">☰ Tiivis</button>'
                  f'<button class="nappi" id="kuuntele">🔊 Kuuntele</button>'
                  f'<button class="nappi" id="top5">🔊 Top 5</button>'
                  f'<button class="nappi" id="nayta-saa">🌤 Sää</button>'
                  f'{"<button class=nappi id=nayta-sahko>⚡ Sähkö</button>" if sahko else ""}'
                  f'{"<button class=nappi id=nayta-paik>📍 Lähiuutiset</button>" if (maakunnat or liikenne) else ""}'
                  f'<button class="nappi" id="nayta-mittari" data-nimi="📊 Klikkimittari">📊<span class="nimi"> Klikkimittari</span><span class="lyh"> Mittari</span></button>'
                  f'<button class="nappi" id="nayta-taustat">💡 Taustat</button>'
                  f'<button class="nappi" id="nayta-tapahtuu">📅 Tänään</button>'
                  f'<button class="nappi" id="nayta-tarinat">🧵 Tarinat</button>'
                  f'{"<button class=nappi id=nayta-tila>🩺 Tila</button>" if tilatiedot else ""}'
                  f'<a class="nappi" id="arkisto-nappi" href="{juuri}arkisto/">🗂 Arkisto</a>'
                  f'<button class="nappi" id="avaa-asetukset">⚙️ Asetukset</button>'
                  f'<button class="nappi" id="asenna" hidden>📲 Asenna</button>'
                  f'<button class="nappi" id="lisaa-napit" aria-label="Lisää" hidden>⋯<span class="nimi"> Lisää</span></button></div>'
                  f'<div class="lisaa-paneeli" id="lisaa-paneeli" hidden></div>'
                  f'<input id="haku" hidden type="search" placeholder="🔍 Hae uutisista ja arkistosta…" '
                  f'data-src="{juuri}arkisto/haku.json" autocomplete="off">'
                  f'<div class="laatikko paik" id="hakutulokset" hidden></div>'
                  f'<div class="laatikko" id="asetukset" hidden>'
                  f'<h3><span>⚙️ Asetukset</span><button class="linkkinappi" id="sulje-asetukset">Sulje</button></h3>'
                  f'<div class="as-rivi"><span>Teema</span><span class="seg">'
                  f'<button class="nappi pieni" data-teema="auto">Auto</button>'
                  f'<button class="nappi pieni" data-teema="light">Vaalea</button>'
                  f'<button class="nappi pieni" data-teema="dark">Tumma</button></span></div>'
                  f'<div class="as-rivi"><span>Selkokieli</span><span class="seg">'
                  f'<button class="nappi pieni" data-selko="0">Pois</button>'
                  f'<button class="nappi pieni" data-selko="1">Päällä</button></span></div>'
                  f'<div class="as-rivi"><span>Tekstikoko</span><span class="seg">'
                  f'<button class="nappi pieni" id="as-pienempi">A−</button><span id="as-koko"></span>'
                  f'<button class="nappi pieni" id="as-isompi">A+</button></span></div>'
                  f'<h4>Työkalurivi</h4><p class="selite">Valitse napit, jotka näkyvät aina. Muut löytyvät ⋯ Lisää -valikosta.</p>'
                  f'<div class="chipit" id="as-napit"></div>'
                  f'<h4>Aiheet</h4><p class="selite">Napauta: ⭐ suosikki (nousee ylemmäs) → 🚫 piilota → tavallinen</p>'
                  f'<div class="chipit" id="as-aiheet"></div>'
                  f'<h4>Mediat</h4><p class="selite">Piilotetun median jutut näkyvät vain, jos joku muu media uutisoi samasta.</p>'
                  f'<div class="chipit" id="as-mediat"></div>'
                  f'<p class="selite">Vinkki: pyyhkäise juttua sivulle, niin se merkitään luetuksi (tai takaisin lukemattomaksi).</p></div>'
                  f'{json_skripti("asetus-data", {"luokat": kaikki_luokat, "mediat": lahteet})}')
    sahko_html = (f'<div class="laatikko" id="sahko" hidden></div>{json_skripti("sahko-data", sahko)}'
                  if sahko and not arkistoitu else "")
    paik_html = (f'<div class="laatikko paik" id="paik" hidden></div>{json_skripti("paik-data", maakunnat or {})}'
                 f'{json_skripti("liikenne-data", liikenne or [])}'
                 if (maakunnat or liikenne) and not arkistoitu else "")
    urheilu_html = ("<div class='laatikko paik'><h3>🏆 Urheilu</h3><ul>" + "".join(
        f'<li><time>{klo(u["a"])}</time><a href="{e(u["l"])}" target="_blank" rel="noopener">{e(u["o"])}</a></li>'
        for u in urheilu) + "</ul><p class='selite'>Ylen urheilu-uutiset sellaisenaan.</p></div>"
    ) if urheilu and not arkistoitu else ""
    saa_html = (f'<div class="laatikko" id="saa" hidden></div>{json_skripti("varoitukset-data", varoitukset or [])}'
                f'{json_skripti("kp-data", kp or [])}') if not arkistoitu else ""

    # Tänään tapahtuu (uutisista poimittu)
    tap = []
    for x in tulos.get("tanaan") or []:
        if not isinstance(x, dict) or not x.get("mita"):
            continue
        i = x.get("id")
        linkki = uutiset[i]["linkki"] if isinstance(i, int) and 0 <= i < len(uutiset) else ""
        mita = (f'<a href="{e(linkki)}" target="_blank" rel="noopener">{e(x["mita"])}</a>'
                if linkki else e(x["mita"]))
        tap.append(f'<li><time>{e(str(x.get("milloin", "")))}</time>{mita}</li>')
    tapahtuu_html = ('<div class="laatikko paik" id="tapahtuu" hidden><h3>📅 Tänään ja lähipäivinä</h3>' +
                     ("<ul>" + "".join(tap) + "</ul>" if tap else
                      '<p class="selite">Uutisissa ei mainittu tulevia tapahtumia.</p>') +
                     '<p class="selite">Poimittu päivän uutisista, ei kattava kalenteri.</p></div>'
                     ) if not arkistoitu else ""

    # Jatkuvat tarinat
    tar = []
    for j, pv in (jatkuvat_tarinat(jutut, historia, tanaan) if historia else []):
        rivit = "".join(
            f'<li><time>{VK[datetime.fromisoformat(d).weekday()]} {int(d[8:])}.{int(d[5:7])}.</time>'
            f'<a href="{e(h["l"])}" target="_blank" rel="noopener">{e(h["o"])}</a></li>' for d, h in pv)
        nyt_l = paa_linkki(j, uutiset, klikit)
        rivit += (f'<li class="nyt"><time>tänään</time><a href="{e(nyt_l)}" target="_blank" '
                  f'rel="noopener">{e(j.get("otsikko",""))}</a></li>')
        tar.append(f'<div class="tarina"><b>{e(j.get("otsikko",""))}</b>'
                   f'<span class="selite"> · {len(pv) + 1} päivää</span><ol>{rivit}</ol></div>')
    tarinat_html = ('<div class="laatikko" id="tarinat" hidden><h3>🧵 Jatkuvat tarinat</h3>' +
                    ("".join(tar) if tar else
                     '<p class="selite">Ei vielä useamman päivän tarinoita. Niitä kertyy, kun arkisto kasvaa.</p>') +
                    '</div>') if not arkistoitu else ""

    # Tilasivu
    tila_html = ""
    if tilatiedot and not arkistoitu:
        T = tilatiedot
        rivit = "".join(
            f'<span>{e(n)}</span><span class="{"huono" if not m else ""}">{e(tapa)}</span>'
            f'<span class="luku">{m}</span>' for n, tapa, m in T.get("syotteet", []))
        muut = " · ".join(f'{e(k)}: {e(str(v))}' for k, v in T.get("muut", {}).items())
        kaynnistys = KAYNNISTYKSET.get(T.get("kaynnistys"), "")
        virhe = T.get("virhe")
        virhe_html = (f'<p class="huono">Viimeisin tiivistys epäonnistui klo {e(virhe.get("aika",""))}: '
                      f'{e(virhe.get("teksti",""))}</p>') if virhe else '<p class="selite">Ei virheitä viimeisimmässä ajossa.</p>'
        tila_html = (f'<div class="laatikko" id="tila" hidden><h3>🩺 Tila</h3>'
                     f'<div class="tilarivit"><span>Sivu päivitetty</span><b>{nyt}</b>'
                     f'<span>Viimeisin tiivistys</span><b>klo {e(T.get("aika") or "–")}'
                     f'{" (" + e(T["malli"]) + ")" if T.get("malli") else ""}</b>'
                     f'<span>Tiivistyksiä tänään</span><b>{T.get("kertoja", 0)} / {T.get("raja", "")}</b>'
                     f'<span>Tämä ajo</span><b>{e(T.get("syy", ""))}</b>'
                     f'{"<span>Käynnistys</span><b>" + kaynnistys + "</b>" if kaynnistys else ""}'
                     f'</div>{virhe_html}'
                     f'<h4>Syötteet</h4><div class="mittari tilasyotteet">{rivit}</div>'
                     f'<p class="selite">{muut}</p></div>')

    return f"""<!DOCTYPE html><html lang="fi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#0b6e4f">{ALKUSKRIPTI}
<link rel="manifest" href="{juuri}manifest.webmanifest">
<link rel="icon" href="{juuri}icon-192.png"><link rel="apple-touch-icon" href="{juuri}icon-192.png">
<title>Uutiskooste{' ' + e(arkistoitu) if arkistoitu else ''}</title><style>{CSS}</style></head>
<body data-sw="{'' if arkistoitu else 'sw.js'}" data-paivitetty="{'' if arkistoitu else t.isoformat(timespec='seconds')}" data-kooste="{'' if arkistoitu else kooste.isoformat(timespec='seconds')}"><main>
<h1>Uutiskooste</h1>{otsake}
{saa_html}{sahko_html}{paik_html}{tapahtuu_html}{tarinat_html}{tila_html}
<div class="laatikko katsaus lyhyt"><span class="tiiv">{e(tulos.get('yleiskatsaus',''))}</span>{('<span class="selko" hidden>' + e(tulos['yleiskatsaus_selko']) + '</span>') if tulos.get('yleiskatsaus_selko') else ''}</div>
<div class="suodattimet"><button class="on" data-l="Kaikki">Kaikki</button>{napit}
<button class="piilota">Piilota luetut</button></div>
{''.join(kortit[:1])}
<div class="laatikko" id="mittari"{'' if arkistoitu else ' hidden'}><h3>Klikkimittari – klikkiotsikoiden osuus</h3>
<div class="mittari">{mittari}</div>
<p class="selite">Viimeisen vuorokauden otsikot. Sama otsikko arvioidaan useaan kertaan, ja enemmistö ratkaisee.</p>{pahin_html}{tyypit_html}{muutokset_html}{trendi_html}</div>
<div id="kortit">{''.join(kortit[1:])}</div>
{muut_html}
{urheilu_html}
<p class="tyhja">Ei näytettäviä juttuja. Kaikki on luettu! 🎉</p>
<footer>Lähteet: {e(", ".join(lahteet))}, Ylen alueuutiset · Tiivistelmät: Google Gemini ·
Sää: Open-Meteo, Ilmatieteen laitos, NOAA, RainViewer · Sähkö: porssisahko.net · Liikenne: Fintraffic</footer>
</main><script>{JS}</script></body></html>"""


# --- Sovelluksen tiedostot (PWA) ---------------------------------------------

MANIFEST = {
    "name": "Uutiskooste", "short_name": "Uutiskooste",
    "description": "Päivän uutiset ilman klikkiotsikoita",
    "start_url": "./", "scope": "./", "display": "standalone", "lang": "fi",
    "background_color": "#f6f5f2", "theme_color": "#0b6e4f",
    "icons": [{"src": "icon-192.png", "sizes": "192x192", "type": "image/png"},
              {"src": "icon-512.png", "sizes": "512x512", "type": "image/png",
               "purpose": "any maskable"}],
}

SW = """const C='uutiskooste-v2';
self.addEventListener('install',()=>self.skipWaiting());
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(
k.filter(x=>x.startsWith('uutiskooste-')&&x!==C).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{const r=e.request;
if(r.method!=='GET'||r.cache==='no-store'||new URL(r.url).origin!==location.origin)return;
e.respondWith(fetch(r).then(res=>{const c=res.clone();caches.open(C).then(x=>x.put(r,c));return res})
.catch(()=>caches.match(r)))});
"""


def tee_png(koko):
    """Piirtää sovelluskuvakkeen: vihreä tausta ja kolme valkoista 'tekstiriviä'."""
    s = koko / 512
    vihrea, valk = (11, 110, 79, 255), (255, 255, 255, 255)
    rivit = [(150, 190, 120, 392), (236, 276, 120, 392), (322, 362, 120, 300)]
    raaka = bytearray()
    for y in range(koko):
        raaka.append(0)
        yy = y / s
        for x in range(koko):
            xx = x / s
            vari = vihrea
            for y0, y1, x0, x1 in rivit:
                if y0 <= yy < y1 and x0 <= xx < x1:
                    vari = valk
                    break
            raaka.extend(vari)

    def lohko(tyyppi, data):
        return (struct.pack(">I", len(data)) + tyyppi + data +
                struct.pack(">I", zlib.crc32(tyyppi + data) & 0xffffffff))
    return (b"\x89PNG\r\n\x1a\n" + lohko(b"IHDR", struct.pack(">IIBBBBB", koko, koko, 8, 6, 0, 0, 0))
            + lohko(b"IDAT", zlib.compress(bytes(raaka), 9)) + lohko(b"IEND", b""))


def kirjoita_sovellustiedostot(kansio):
    (kansio / "manifest.webmanifest").write_text(json.dumps(MANIFEST, ensure_ascii=False), encoding="utf-8")
    (kansio / "sw.js").write_text(SW, encoding="utf-8")
    for koko in (192, 512):
        (kansio / f"icon-{koko}.png").write_bytes(tee_png(koko))


# --- Arkisto -----------------------------------------------------------------

def paivita_arkisto(arkisto, tulos, uutiset, maakunnat, historia=None):
    """Tallentaa päivän koosteen arkistoon (päivän viimeinen ajo jää voimaan)."""
    arkisto.mkdir(parents=True, exist_ok=True)
    t = datetime.now(HKI)
    teksti = f"{t.day}.{t.month}.{t.year}"
    (arkisto / f"{t.date().isoformat()}.html").write_text(
        tee_html(tulos, uutiset, maakunnat, juuri="../", arkistoitu=teksti, historia=historia), encoding="utf-8")
    raja = (t.date() - timedelta(days=ARKISTO_PAIVAA)).isoformat()
    tiedostot = []
    for p in sorted(arkisto.glob("????-??-??.html"), reverse=True):
        if p.stem < raja:
            p.unlink()
        else:
            tiedostot.append(p)
    VK = ["ma", "ti", "ke", "to", "pe", "la", "su"]
    rivit = "".join(
        f'<a href="{p.name}">{VK[datetime.fromisoformat(p.stem).weekday()]} '
        f'{int(p.stem[8:])}.{int(p.stem[5:7])}.{p.stem[:4]}</a>' for p in tiedostot)
    (arkisto / "index.html").write_text(f"""<!DOCTYPE html><html lang="fi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="manifest" href="../manifest.webmanifest"><link rel="icon" href="../icon-192.png">
<title>Uutiskooste – arkisto</title><style>{CSS}</style></head><body><main>
<h1>Arkisto</h1><p class="paiva">Kunkin päivän viimeisin kooste, {ARKISTO_PAIVAA} päivää taaksepäin.</p>
<div class="tyokalut"><a class="nappi" href="../">← Tuorein kooste</a></div>
<div class="laatikko arkisto-lista">{rivit}</div></main></body></html>""", encoding="utf-8")


# --- Pääohjelma --------------------------------------------------------------

# --- Tila: edellinen tiivistys ------------------------------------------------

def lue_tila(polku):
    try:
        tila = json.loads(polku.read_text(encoding="utf-8"))
        for u in tila.get("uutiset", []):
            u["aika"] = lue_aika(u.get("aika"))
        return tila
    except (OSError, ValueError):
        return {}


def tallenna_tila(polku, tila):
    data = dict(tila)
    data["uutiset"] = [{**u, "aika": u["aika"].isoformat() if u["aika"] else None}
                       for u in tila["uutiset"]]
    polku.parent.mkdir(parents=True, exist_ok=True)
    polku.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")


def kirjoita_kooste_json(polku, tulos, uutiset, tiivistetty=None, enintaan=40):   # tiivistetty = datetime
    """Kevyt JSON kotinäytön widgetille: jutut tärkeysjärjestyksessä."""
    klikit = {i for i in tulos.get("klikkiotsikot", []) if isinstance(i, int)}
    jutut = sorted(tulos.get("jutut", []),
                   key=lambda j: (-int(j.get("tarkeys", 0) or 0), -len(j.get("uutiset", []))))
    rivit = []
    for j in jutut:
        idt = [i for i in j.get("uutiset", []) if isinstance(i, int) and 0 <= i < len(uutiset)]
        if not idt or not j.get("otsikko"):
            continue
        ajat = [uutiset[i]["aika"] for i in idt if uutiset[i].get("aika")]
        rivit.append({"id": paa_linkki(j, uutiset, klikit) or j["otsikko"], "o": j["otsikko"][:160],
                      "s": (j.get("lyhyt") or j["otsikko"])[:60],
                      "t": (j.get("tiivistelma") or "")[:220], "c": j.get("luokka", "Muut"),
                      "l": paa_linkki(j, uutiset, klikit), "n": len(idt),
                      "a": max(ajat).isoformat() if ajat else "", "k": any(i in klikit for i in idt),
                      "w": int(j.get("tarkeys", 0) or 0)})
        if len(rivit) >= enintaan:
            break
    tiivistetty = tiivistetty or datetime.now(HKI)
    data = {"paivitetty": tiivistetty.isoformat(timespec="seconds"), "tiivistetty": f"{tiivistetty:%H.%M}",
            "yleiskatsaus": (tulos.get("yleiskatsaus") or "")[:600], "jutut": rivit}
    polku.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")


def seuraa_otsikoita(polku, uutiset, tunnit=24, tallenna=True):
    """Huomaa, jos media vaihtaa saman jutun (sama linkki) otsikkoa. Palauttaa muutokset."""
    try:
        data = json.loads(polku.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        data = {}
    nahdyt, muutokset = data.get("nahdyt", {}), data.get("muutokset", [])
    nyt = datetime.now(HKI)
    norm = lambda s: re.sub(r"\W+", " ", (s or "").lower()).strip()
    for u in uutiset:
        l = u.get("linkki")
        if not l or "news.google.com" in l or not u.get("otsikko"):
            continue
        vanha = nahdyt.get(l)
        if vanha and norm(vanha["o"]) != norm(u["otsikko"]):
            muutokset.append({"linkki": l, "lahde": u["lahde"], "ennen": vanha["o"],
                              "jalkeen": u["otsikko"], "aika": nyt.isoformat(timespec="minutes")})
            print(f"  Otsikko muuttui ({u['lahde']}): {vanha['o']} → {u['otsikko']}")
        if not vanha or norm(vanha["o"]) != norm(u["otsikko"]):
            nahdyt[l] = {"o": u["otsikko"], "t": nyt.isoformat(timespec="minutes")}
        elif vanha["t"] < (nyt - timedelta(hours=12)).isoformat(timespec="minutes"):
            vanha["t"] = nyt.isoformat(timespec="minutes")
    raja = (nyt - timedelta(hours=48)).isoformat(timespec="minutes")
    nahdyt = {k: v for k, v in nahdyt.items() if v["t"] >= raja}
    raja24 = (nyt - timedelta(hours=tunnit)).isoformat(timespec="minutes")
    muutokset = [m for m in muutokset if m["aika"] >= raja24]
    if tallenna:
        polku.parent.mkdir(parents=True, exist_ok=True)
        polku.write_text(json.dumps({"nahdyt": nahdyt, "muutokset": muutokset}, ensure_ascii=False), encoding="utf-8")
    # Hetki hetkeltä -seurannoissa sama linkki saa toistuvasti aivan uuden aiheen: ei lasketa
    irralliset = {}
    for m in muutokset:
        if not sanat(m["ennen"]) & sanat(m["jalkeen"]):
            irralliset[m["linkki"]] = irralliset.get(m["linkki"], 0) + 1
    return [m for m in muutokset if irralliset.get(m["linkki"], 0) < 2]


def avain(u):
    return u["linkki"] or u["otsikko"]


def tiivistetty_aika(tila):
    """Milloin viimeisin tiivistys tehtiin. Vanhassa tilassa on vain päivä ja kellonaika."""
    leima = lue_aika(tila.get("leima"))
    if leima:
        return leima.astimezone(HKI)
    try:
        return datetime.strptime(f'{tila["paiva"]} {tila["aika"]}', "%Y-%m-%d %H.%M").replace(tzinfo=HKI)
    except (KeyError, TypeError, ValueError):
        return None


def paata_tiivistys(tila, uutiset, nyt, pakota=False):
    """Tehdäänkö uusi tiivistys? Palauttaa (päätös, syy)."""
    if pakota:
        return True, "pakotettu"
    if not tila.get("tulos"):
        return True, "ei aiempaa tiivistystä"
    kertoja = tila.get("kertoja", 0) if tila.get("paiva") == nyt.date().isoformat() else 0
    if kertoja >= PAIVARAJA:
        return False, f"päiväraja {PAIVARAJA} täynnä"
    edellinen = tiivistetty_aika(tila)
    vali = VALI_YO if nyt.hour < 5 else VALI_PAIVA
    kulunut = (nyt - edellinen).total_seconds() / 60 if edellinen else vali
    if 0 <= kulunut < vali:
        return False, f"edellisestä {kulunut:.0f} min (väli {vali} min)"
    edelliset = {avain(u) for u in tila.get("uutiset", [])}
    uusia = sum(1 for u in uutiset if avain(u) not in edelliset)
    if uusia < UUSIA_VAHINTAAN:
        return False, f"vain {uusia} uutta otsikkoa (raja {UUSIA_VAHINTAAN})"
    return True, f"{uusia} uutta otsikkoa"


def github_api(polku, data=None):
    """Kutsuu GitHub Actionsin rajapintaa workflow'n omalla väliaikaisella tunnuksella."""
    req = urllib.request.Request(
        f'https://api.github.com/repos/{os.environ["GITHUB_REPOSITORY"]}/actions/{polku}',
        data=None if data is None else json.dumps(data).encode(),
        headers={"Authorization": f'Bearer {os.environ["GITHUB_TOKEN"]}', "User-Agent": "Uutiskooste",
                 "Accept": "application/vnd.github+json"})
    for yritys in range(3):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                teksti = r.read()
            return json.loads(teksti) if teksti else {}
        except OSError as e:
            virhe = e
            print(f"  ! GitHubin rajapinta: {e}", file=sys.stderr)
            if yritys < 2:
                time.sleep(20)
    sys.exit(f"Seuraavaa päivitystä ei voitu käynnistää: {virhe}")


def jatka_ketjua():
    """Käynnistää seuraavan päivityksen. GitHubin oma ajastus jättää suurimman osan ajoista väliin,
    joten jokainen ajo käynnistää seuraavan. Odotuksen hoitaa ympäristön "ajastin" Wait timer."""
    ajo = int(os.environ["GITHUB_RUN_ID"])
    tiedosto = os.environ.get("GITHUB_WORKFLOW_REF", "").split("@")[0].rsplit("/", 1)[-1] or "uutiskooste.yml"
    alku = lue_aika(github_api(f"runs/{ajo}")["run_started_at"])
    kulunut = (datetime.now(timezone.utc) - alku).total_seconds() / 60
    if kulunut < KETJUN_ODOTUS:
        print("::warning::Ajastin puuttuu, joten seuraavaa päivitystä ei käynnistetä. "
              "Lisää se: Settings > Environments > ajastin > Wait timer 55.")
        return
    ajot = github_api(f"workflows/{tiedosto}/runs?per_page=20")["workflow_runs"]
    if any(a["id"] > ajo and a["status"] != "completed" for a in ajot):
        print("Uudempi ajo on käynnissä tai odottaa: se jatkaa ketjua.")
        return
    github_api(f"workflows/{tiedosto}/dispatches",
               {"ref": os.environ.get("GITHUB_REF_NAME", "main"), "inputs": {"pakota": "false"}})
    print(f"Seuraava päivitys käynnistetty, {kulunut:.0f} min tämän ajon alusta.")


def main():
    p = argparse.ArgumentParser(description="Uutiskooste – tiivistää uutisotsikot.")
    p.add_argument("--tunnit", type=int, default=24, help="aikaikkuna tunteina (oletus 24)")
    p.add_argument("--malli", help=f"Gemini-malli (oletus: {', '.join(MALLIT)})")
    p.add_argument("--ulos", default="site/index.html", help="tulostiedosto")
    p.add_argument("--arkisto", help="arkistokansio repossa (esim. arkisto); tallentaa myös tilan")
    p.add_argument("--pakota", action="store_true", help="tiivistä aina, ohita säästösäännöt")
    p.add_argument("--ei-avausta", action="store_true", help="älä avaa selainta")
    p.add_argument("--seuraava", action="store_true", help="käynnistä seuraava päivitys (vain GitHub Actionsissa)")
    a = p.parse_args()
    if a.seuraava:
        return jatka_ketjua()

    avain_api = os.environ.get("GEMINI_API_KEY")
    if not avain_api:
        sys.exit("Aseta ensin ympäristömuuttuja GEMINI_API_KEY.")
    mallit = [a.malli] if a.malli else MALLIT
    tilapolku = Path(a.arkisto or ".").resolve() / "tila.json"
    tila = lue_tila(tilapolku)

    SYOTETILA.clear()
    print("Haetaan syötteitä…")
    with ThreadPoolExecutor(max_workers=3) as ex:
        f_uutiset = ex.submit(hae_kaikki, a.tunnit)
        f_maakunnat = ex.submit(hae_maakunnat)
        f_sahko = ex.submit(hae_sahko)
        f_liikenne = ex.submit(hae_liikenne)
        f_urheilu = ex.submit(hae_urheilu)
        f_varoitukset = ex.submit(hae_varoitukset)
        f_kp = ex.submit(hae_kp)
        uutiset, maakunnat, sahko = f_uutiset.result(), f_maakunnat.result(), f_sahko.result()
        liikenne, urheilu = f_liikenne.result(), f_urheilu.result()
        varoitukset, kp = f_varoitukset.result(), f_kp.result()
    historiapolku = tilapolku.parent / "historia.json"
    try:
        historia = json.loads(historiapolku.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        historia = {}

    # Päätetään, tehdäänkö uusi tiivistys
    nyt = datetime.now(HKI)
    tanaan = nyt.date().isoformat()
    kertoja = tila.get("kertoja", 0) if tila.get("paiva") == tanaan else 0
    onko_vanha = bool(tila.get("tulos"))
    if not uutiset and not onko_vanha:
        sys.exit("Yhtään uutista ei saatu haettua.")
    tiivista, syy = paata_tiivistys(tila, uutiset, nyt, a.pakota)
    uusi_kooste = False
    print(f"Tiivistys {'tehdään' if tiivista else 'ohitetaan'}: {syy} · tänään {kertoja}/{PAIVARAJA}")

    if tiivista and uutiset:
        try:
            print(f"Tiivistetään {len(uutiset)} uutista…")
            tulos = yhdista_arviot(tilapolku.parent / "arviot.json",
                                   kutsu_gemini(uutiset, mallit, avain_api), uutiset)
            ilmoitetut = tila.get("ilmoitetut", [])
            tila = {"paiva": tanaan, "kertoja": kertoja + 1, "tulos": tulos,
                    "uutiset": uutiset, "aika": f"{nyt:%H.%M}", "ilmoitetut": ilmoitetut,
                    "leima": nyt.isoformat(timespec="seconds"), "malli": GEMINI_INFO.get("malli", "")}
            uusi_kooste = True
            syy = f"tiivistetty ({syy})"
            aihe = os.environ.get("NTFY_TOPIC", "").strip()
            if aihe and onko_vanha:   # ei ilmoituksia ensimmäisellä ajolla
                laheta_ilmoitukset(tulos, uutiset, tila, aihe)
            tallenna_tila(tilapolku, tila)
            historia = paivita_historia(historia, tulos, uutiset, tanaan)
            historiapolku.write_text(json.dumps(historia, ensure_ascii=False), encoding="utf-8")
        except RuntimeError as e:
            if not onko_vanha:
                sys.exit(str(e))
            print(f"  ! {e}\n  Käytetään edellistä tiivistystä.", file=sys.stderr)
            tila["virhe"] = {"aika": f"{nyt:%H.%M}", "teksti": str(e)[:240]}
            syy = "tiivistys epäonnistui, näytetään edellinen"
            tallenna_tila(tilapolku, tila)
    else:
        syy = f"tiivistys ohitettu ({syy})"
    tulos, uutiset_sivulle = tila["tulos"], tila["uutiset"]
    if not uusi_kooste:   # tuoreet otsikot näkyvät Muut otsikot -listalla ilman uutta tiivistystäkin
        vanhat = {avain(u) for u in uutiset_sivulle}
        uutiset_sivulle = uutiset_sivulle + [u for u in uutiset if avain(u) not in vanhat]
    # Arkistokansioon kirjoitetaan vain, kun kooste on uusi: repo kasvaa hitaammin
    otsikkomuutokset = seuraa_otsikoita(tilapolku.parent / "otsikot.json", uutiset, tallenna=uusi_kooste)
    yht = {}
    for n, tapa, m in SYOTETILA:      # sama media voi olla kahdessa syötteessä
        t0, m0 = yht.get(n, (tapa, 0))
        yht[n] = (tapa if m else t0, m0 + m)
    tilatiedot = {
        "syotteet": [(n, t if m else "ei saatu", m) for n, (t, m) in yht.items()],
        "kertoja": tila.get("kertoja", 0) if tila.get("paiva") == tanaan else 0,
        "raja": PAIVARAJA, "aika": tila.get("aika"), "malli": tila.get("malli"),
        "virhe": tila.get("virhe"), "syy": syy, "kaynnistys": os.environ.get("KAYNNISTYS", ""),
        "muut": {"Maakuntia": len(maakunnat), "Liikennetiedotteita": len(liikenne),
                 "Urheilu-uutisia": len(urheilu), "Sähkön hinnat": "ok" if sahko else "ei saatu",
                 "Säävaroituksia": len(varoitukset), "Kp-ennuste": "ok" if kp else "ei saatu"},
    }

    polku = Path(a.ulos).resolve()
    polku.parent.mkdir(parents=True, exist_ok=True)
    kooste_aika = tiivistetty_aika(tila) or nyt
    polku.write_text(tee_html(tulos, uutiset_sivulle, maakunnat, sahko, tiivistetty=kooste_aika,
                              historia=historia, liikenne=liikenne, urheilu=urheilu,
                              tilatiedot=tilatiedot, varoitukset=varoitukset, kp=kp,
                              otsikkomuutokset=otsikkomuutokset), encoding="utf-8")
    kirjoita_sovellustiedostot(polku.parent)
    kirjoita_kooste_json(polku.parent / "kooste.json", tulos, uutiset_sivulle, kooste_aika)
    (polku.parent / "versio.json").write_text(
        json.dumps({"kooste": kooste_aika.isoformat(timespec="seconds")}), encoding="utf-8")
    if a.arkisto:
        arkisto = Path(a.arkisto).resolve()
        if uusi_kooste or not (arkisto / "index.html").exists():
            paivita_arkisto(arkisto, tulos, uutiset_sivulle, maakunnat, historia)
        (arkisto / "haku.json").unlink(missing_ok=True)   # tehdään historiasta suoraan sivustolle
        shutil.copytree(arkisto, polku.parent / "arkisto", dirs_exist_ok=True)
        kirjoita_haku(polku.parent / "arkisto", historia)
    print(f"Valmis: {polku}")
    if not a.ei_avausta:
        avaa(polku)


def avaa(polku):
    """Avaa tiedoston selaimessa. Androidin Termuxissa käytetään termux-openia."""
    if "com.termux" in os.environ.get("PREFIX", ""):
        import subprocess
        if shutil.which("termux-open"):
            subprocess.run(["termux-open", "--content-type", "text/html", str(polku)])
        return
    webbrowser.open(polku.as_uri())


if __name__ == "__main__":
    main()
