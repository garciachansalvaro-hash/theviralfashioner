#!/usr/bin/env python3
"""
fetch_news.py
Lee los feeds RSS de Sneaker News, Hypebeast y Highsnobiety,
limpia el contenido y genera news.json para la web de @theviralfashioner.
Solo usa la biblioteca estándar de Python (sin dependencias externas).
"""

from __future__ import annotations

import email.utils
import hashlib
import html
import json
import re
import sys
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

FALLBACK_IMAGE = (
    "https://placehold.co/900x600/141417/c6ff00?text=%40theviralfashioner"
)
OUTPUT_FILE = Path(__file__).resolve().parent / "news.json"
MAX_ITEMS_PER_FEED = 6
REQUEST_TIMEOUT = 15

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

FEEDS = [
    {
        "source": "Sneaker News",
        "url": "https://sneakernews.com/feed/",
        "category": "Zapatillas",
        "themes": ["lime", "pink", "obsidian"],
    },
    {
        "source": "Hypebeast",
        "url": "https://hypebeast.com/feed",
        "category": "Streetwear",
        "themes": ["obsidian", "blue", "lime"],
    },
    {
        "source": "Highsnobiety",
        "url": "https://www.highsnobiety.com/feed/",
        "category": "Colaboraciones",
        "themes": ["amber", "pink", "blue"],
    },
]

SPANISH_MONTHS = {
    1: "Ene",
    2: "Feb",
    3: "Mar",
    4: "Abr",
    5: "May",
    6: "Jun",
    7: "Jul",
    8: "Ago",
    9: "Sep",
    10: "Oct",
    11: "Nov",
    12: "Dic",
}

CONTENT_ENCODED_TAG = "{http://purl.org/rss/1.0/modules/content/}encoded"
MEDIA_NS = "http://search.yahoo.com/mrss/"
ATOM_NS = "http://www.w3.org/2005/Atom"

IMG_SRC_RE = re.compile(
    r"<img[^>]+(?:src|data-src|data-lazy-src)=[\"']([^\"']+)[\"']",
    re.IGNORECASE,
)
OG_IMAGE_PATTERNS = [
    re.compile(
        r"<meta[^>]+property=[\"']og:image[\"'][^>]+content=[\"']([^\"']+)[\"']",
        re.IGNORECASE,
    ),
    re.compile(
        r"<meta[^>]+content=[\"']([^\"']+)[\"'][^>]+property=[\"']og:image[\"']",
        re.IGNORECASE,
    ),
    re.compile(
        r"<meta[^>]+name=[\"']twitter:image[\"'][^>]+content=[\"']([^\"']+)[\"']",
        re.IGNORECASE,
    ),
]
HTML_TAG_RE = re.compile(r"<[^>]+>")
WHITESPACE_RE = re.compile(r"\s+")
BOILERPLATE_PATTERNS = [
    re.compile(r"©\s*Sneaker News.*$", re.IGNORECASE | re.DOTALL),
    re.compile(r"The post .*? appeared first on .*$", re.IGNORECASE | re.DOTALL),
    re.compile(r"Click here to view full gallery at Hypebeast.*$", re.IGNORECASE | re.DOTALL),
    re.compile(r"Read more at Hypebeast.*$", re.IGNORECASE | re.DOTALL),
]


def http_get(url: str, max_bytes: int | None = None, timeout: int = REQUEST_TIMEOUT) -> bytes:
    """Descarga contenido HTTP con cabeceras de navegador."""
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/xml, text/xml, text/html, */*",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(max_bytes) if max_bytes else resp.read()


def clean_html_text(raw: str, max_length: int = 260) -> str:
    """Elimina etiquetas HTML, decodifica entidades y recorta limpiamente."""
    if not raw:
        return ""
    # Quitar bloques <script> y <style> si existieran
    text = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", raw, flags=re.IGNORECASE | re.DOTALL)
    # Sustituir saltos de párrafo/línea por espacio
    text = re.sub(r"</?(?:p|br|div|li|h[1-6])[^>]*>", " ", text, flags=re.IGNORECASE)
    text = HTML_TAG_RE.sub(" ", text)
    # Decodificar entidades HTML (a veces doblemente codificadas en RSS)
    text = html.unescape(html.unescape(text))
    # Eliminar textos legales / pie de feed
    for pattern in BOILERPLATE_PATTERNS:
        text = pattern.sub("", text)
    text = WHITESPACE_RE.sub(" ", text).strip()

    if len(text) > max_length:
        truncated = text[: max_length - 1].rsplit(" ", 1)[0].rstrip(".,;:-")
        text = f"{truncated}…"
    return text


def parse_pub_date(raw_date: str | None) -> tuple[datetime, str]:
    """Convierte la fecha RSS en datetime UTC y cadena legible en español."""
    dt: datetime | None = None
    if raw_date:
        raw_date = raw_date.strip()
        try:
            dt = email.utils.parsedate_to_datetime(raw_date)
        except (TypeError, ValueError):
            try:
                dt = datetime.fromisoformat(raw_date.replace("Z", "+00:00"))
            except ValueError:
                dt = None

    if dt is None:
        dt = datetime.now(timezone.utc)
    elif dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    else:
        dt = dt.astimezone(timezone.utc)

    month_es = SPANISH_MONTHS.get(dt.month, "")
    formatted = f"{dt.day} {month_es} {dt.year}"
    return dt, formatted


def is_valid_image_url(url: str | None) -> bool:
    """Comprueba que la URL de imagen sea válida y no un pixel de tracking."""
    if not url:
        return False
    url = url.strip()
    if not (url.startswith("http://") or url.startswith("https://")):
        return False
    lowered = url.lower()
    blocked_fragments = (
        "pixel",
        "tracking",
        "doubleclick",
        "gravatar.com",
        "1x1",
        "feedburner",
        "s.w.org/images/core/emoji",
    )
    return not any(b in lowered for b in blocked_fragments)


def fetch_og_image(article_url: str) -> str | None:
    """Intenta extraer og:image o twitter:image de la página del artículo."""
    if not article_url:
        return None
    try:
        snippet = http_get(article_url, max_bytes=65536, timeout=8).decode(
            "utf-8", errors="ignore"
        )
    except Exception:
        return None

    for pattern in OG_IMAGE_PATTERNS:
        match = pattern.search(snippet)
        if match:
            candidate = html.unescape(match.group(1).strip())
            if is_valid_image_url(candidate):
                return candidate
    return None


def extract_image(item: ET.Element, description_html: str, content_html: str, link: str) -> str:
    """Extrae la mejor imagen disponible del elemento RSS o usa el fallback."""
    # 1. media:content / media:thumbnail
    for tag in (f"{{{MEDIA_NS}}}content", f"{{{MEDIA_NS}}}thumbnail"):
        for media_el in item.findall(tag):
            url = media_el.attrib.get("url")
            if is_valid_image_url(url):
                return url.strip()

    # 2. <enclosure type="image/..." url="...">
    for enc in item.findall("enclosure"):
        enc_type = (enc.attrib.get("type") or "").lower()
        url = enc.attrib.get("url")
        if (not enc_type or enc_type.startswith("image/")) and is_valid_image_url(url):
            return url.strip()

    # 3. Etiquetas <img> dentro de description o content:encoded
    for html_block in (description_html, content_html):
        if not html_block:
            continue
        for match in IMG_SRC_RE.findall(html_block):
            candidate = html.unescape(match.strip())
            if is_valid_image_url(candidate):
                return candidate

    # 4. Intentar og:image del artículo (útil para Highsnobiety)
    og_img = fetch_og_image(link)
    if og_img:
        return og_img

    return FALLBACK_IMAGE


def make_stable_id(link: str, title: str) -> str:
    """Genera un ID determinista y seguro para atributos HTML/JS."""
    seed = (link or title).strip().encode("utf-8")
    digest = hashlib.sha1(seed).hexdigest()[:10]
    slug = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")[:28].rstrip("-")
    return f"{slug}-{digest}" if slug else f"news-{digest}"


def deterministic_votes(item_id: str) -> tuple[int, int]:
    """Genera votos iniciales deterministas para no alterar news.json sin cambios reales."""
    digest = hashlib.md5(item_id.encode("utf-8")).digest()
    cop = 35 + (digest[0] % 95)
    drop = 8 + (digest[1] % 28)
    return cop, drop


def parse_feed(feed_cfg: dict[str, Any]) -> list[dict[str, Any]]:
    """Descarga y parsea un feed RSS individual."""
    url = feed_cfg["url"]
    source = feed_cfg["source"]
    category = feed_cfg["category"]
    themes = feed_cfg["themes"]

    print(f"[INFO] Leyendo feed: {source} ({url})")
    raw_xml = http_get(url)
    root = ET.fromstring(raw_xml)

    # Soporta RSS (<item>) y Atom (<entry>)
    entries = root.findall(".//item")
    if not entries:
        entries = root.findall(f".//{{{ATOM_NS}}}entry")

    parsed: list[dict[str, Any]] = []
    for idx, entry in enumerate(entries[:MAX_ITEMS_PER_FEED]):
        raw_title = (
            entry.findtext("title")
            or entry.findtext(f"{{{ATOM_NS}}}title")
            or ""
        )
        title = clean_html_text(raw_title, max_length=160)
        if not title:
            continue

        link = (entry.findtext("link") or "").strip()
        if not link:
            link_el = entry.find(f"{{{ATOM_NS}}}link")
            if link_el is not None:
                link = (link_el.attrib.get("href") or "").strip()

        raw_date = (
            entry.findtext("pubDate")
            or entry.findtext(f"{{{ATOM_NS}}}updated")
            or entry.findtext(f"{{{ATOM_NS}}}published")
        )
        dt_utc, date_display = parse_pub_date(raw_date)

        desc_html = (
            entry.findtext("description")
            or entry.findtext(f"{{{ATOM_NS}}}summary")
            or ""
        )
        content_html = (
            entry.findtext(CONTENT_ENCODED_TAG)
            or entry.findtext(f"{{{ATOM_NS}}}content")
            or ""
        )

        summary = clean_html_text(desc_html, max_length=260)
        if len(summary) < 40 and content_html:
            summary = clean_html_text(content_html, max_length=260)
        if not summary:
            summary = f"Novedad publicada en {source}. Pulsa para ver todos los detalles del drop."

        image_url = extract_image(entry, desc_html, content_html, link)
        item_id = make_stable_id(link, title)
        initial_cop, initial_drop = deterministic_votes(item_id)

        parsed.append(
            {
                "id": item_id,
                "pinnedOrder": None,
                "title": title,
                "category": category,
                "price": date_display,
                "sku": source.upper(),
                "source": source,
                "theme": themes[idx % len(themes)],
                "image": image_url,
                "date": f"{date_display} • {source}",
                "publishedAt": dt_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "summary": summary,
                "link": link,
                "initialCop": initial_cop,
                "initialDrop": initial_drop,
            }
        )

    print(f"[OK] {source}: {len(parsed)} noticias extraídas")
    return parsed


def main() -> int:
    all_items: list[dict[str, Any]] = []
    seen_keys: set[str] = set()

    for feed_cfg in FEEDS:
        try:
            items = parse_feed(feed_cfg)
            for item in items:
                dedupe_key = (item["link"] or item["title"]).strip().lower()
                if dedupe_key in seen_keys:
                    continue
                seen_keys.add(dedupe_key)
                all_items.append(item)
        except (urllib.error.URLError, ET.ParseError, TimeoutError, Exception) as exc:
            print(
                f"[WARN] Error leyendo {feed_cfg['source']}: {exc}",
                file=sys.stderr,
            )

    if not all_items:
        print(
            "[ERROR] No se pudo obtener ninguna noticia de los feeds RSS.",
            file=sys.stderr,
        )
        return 1

    # Ordenar de más reciente a más antigua
    all_items.sort(key=lambda x: x["publishedAt"], reverse=True)

    # Marcar los 3 primeros elementos como fijados (pinnedOrder: 1, 2, 3)
    for idx, item in enumerate(all_items):
        item["pinnedOrder"] = idx + 1 if idx < 3 else None

    OUTPUT_FILE.write_text(
        json.dumps(all_items, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"[OK] Guardadas {len(all_items)} noticias en {OUTPUT_FILE}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
