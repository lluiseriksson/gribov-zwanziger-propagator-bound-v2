#!/usr/bin/env python3
"""pypdf-compatible Page-1 vertical left-margin AIRR.SCIENCE stamper."""
from __future__ import annotations

import io
import pathlib
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pypdf import PdfReader, PdfWriter


def stamp_pdf(src_pdf: pathlib.Path, dst_pdf: pathlib.Path, stamp_text: str) -> None:
    writer = PdfWriter(clone_from=str(src_pdf))
    page0 = writer.pages[0]
    w_pt = float(page0.mediabox.width)
    h_pt = float(page0.mediabox.height)
    font_sz = 16.5 if len(stamp_text) <= 64 else max(14.5, 16.5 * (64.0 / len(stamp_text)))

    fig = plt.figure(figsize=(w_pt / 72.0, h_pt / 72.0), dpi=72)
    fig.patch.set_alpha(0.0)
    fig.text(
        0.36 / (w_pt / 72.0),
        0.5,
        stamp_text,
        rotation=90,
        ha="center",
        va="center",
        fontsize=font_sz,
        fontfamily="DejaVu Serif",
        fontweight="bold",
        color="#4a4a4a",
    )
    buf = io.BytesIO()
    fig.savefig(buf, format="pdf", transparent=True)
    plt.close(fig)
    buf.seek(0)
    overlay_page = PdfReader(buf).pages[0]
    page0.merge_page(overlay_page)
    with dst_pdf.open("wb") as f:
        writer.write(f)
    print(f"Stamped {dst_pdf} ({font_sz:.2f}pt bold): {stamp_text}")


if __name__ == "__main__":
    src = pathlib.Path(sys.argv[1])
    dst = pathlib.Path(sys.argv[2])
    text = sys.argv[3]
    stamp_pdf(src, dst, text)
