#!/usr/bin/env python3
"""Render the Mermaid graphs of a Markdown file with headless Chrome and Mermaid 10 (from a CDN).

    python3 scripts/render_graphs.py README.md OUT_DIR
    python3 scripts/render_graphs.py GRAPH.md OUT_DIR

For every ```mermaid block it writes OUT_DIR/<file>-<i>-default.png (light) and
OUT_DIR/<file>-<i>-dark.png (dark), and prints the width and height of the drawn graph, so that
the README graph can be kept at about 1500 px wide or less (formal-verification/CLAUDE.md).
Needs `google-chrome` on the PATH, network access to cdn.jsdelivr.net, and Pillow for the sizes.
"""
import html
import pathlib
import re
import subprocess
import sys


def render(src: pathlib.Path, out: pathlib.Path) -> None:
    blocks = re.findall(r"```mermaid\n(.*?)```", src.read_text(), flags=re.S)
    for i, block in enumerate(blocks):
        for theme, bg in (("default", "#ffffff"), ("dark", "#0d1117")):
            page = f"""<html><body style="background:{bg};margin:0">
<pre class="mermaid">{html.escape(block)}</pre>
<script type="module">
import mermaid from 'https://cdn.jsdelivr.net/npm/mermaid@10/dist/mermaid.esm.min.mjs';
mermaid.initialize({{startOnLoad:true, theme:'{theme}', flowchart:{{useMaxWidth:false}}}});
</script></body></html>"""
            page_file = out / f"{src.stem}-{i}-{theme}.html"
            page_file.write_text(page)
            png = page_file.with_suffix(".png")
            subprocess.run(
                ["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox",
                 f"--screenshot={png}", "--window-size=3200,4200", "--virtual-time-budget=15000",
                 f"file://{page_file.resolve()}"],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180, check=False)
            print(png, size_of(png))


def size_of(png: pathlib.Path) -> str:
    try:
        from PIL import Image, ImageChops
    except ImportError:
        return "(install Pillow for the size)"
    if not png.exists():
        return "(not rendered)"
    im = Image.open(png).convert("RGB")
    box = ImageChops.difference(im, Image.new("RGB", im.size, im.getpixel((5, 5)))).getbbox()
    return f"{box[2] - box[0]}x{box[3] - box[1]} px" if box else "(empty)"


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    out_dir = pathlib.Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)
    render(pathlib.Path(sys.argv[1]), out_dir)
