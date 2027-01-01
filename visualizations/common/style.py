"""Shared publication style, output writer and validation records.

All figures in the portfolio import this module so that typography, colour,
line weights, output formats and provenance metadata are identical.

Typography uses matplotlib's built-in Computer Modern fonts and its TeX-subset
math renderer (mathtext, fontset ``cm``), so figures reproduce without a TeX
installation.  Colours follow the Okabe–Ito colour-blind-safe palette;
continuous fields use ``cividis`` (sequential) or ``PuOr`` (signed).
"""
from __future__ import annotations

import json
import logging
import os
from dataclasses import dataclass, field, asdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
logging.getLogger("fontTools").setLevel(logging.ERROR)
import matplotlib.pyplot as plt  # noqa: E402

# Okabe & Ito (2008) colour-blind-safe palette.
OI = {
    "black": "#000000",
    "orange": "#E69F00",
    "sky": "#56B4E9",
    "green": "#009E73",
    "yellow": "#F0E442",
    "blue": "#0072B2",
    "vermillion": "#D55E00",
    "purple": "#CC79A7",
    "grey": "#7F7F7F",
    "lightgrey": "#D9D9D9",
}
CYCLE = [OI[k] for k in ("blue", "vermillion", "green", "orange", "purple", "sky", "black")]
SEQ_CMAP = "cividis"
DIV_CMAP = "PuOr_r"

# Figure widths in inches (typical two-column journal geometry).
SINGLE = 3.5
ONEHALF = 5.2
DOUBLE = 7.2

# Evidence classes used in captions, figure footers and the manifest.
EVIDENCE = {
    "analytical": "Analytical: exact formula or identity stated in the manuscript",
    "numerical": "Numerical: computation illustrating a stated result; not part of any proof",
    "formalized": "Formalized: structure of Lean 4 declarations cited by the manuscript",
    "illustrative": "Illustrative: explicit example or schematic chosen for exposition",
    "finite-check": "Finite check: exhaustive computation on small instances; not a proof",
}


def apply_style():
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["cmr10", "DejaVu Serif"],
        "mathtext.fontset": "cm",
        "axes.formatter.use_mathtext": True,
        "axes.unicode_minus": False,
        "font.size": 8.5,
        "axes.titlesize": 9,
        "axes.labelsize": 9,
        "legend.fontsize": 7.5,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 7.5,
        "axes.linewidth": 0.6,
        "xtick.major.width": 0.6,
        "ytick.major.width": 0.6,
        "xtick.minor.width": 0.4,
        "ytick.minor.width": 0.4,
        "xtick.direction": "in",
        "ytick.direction": "in",
        "xtick.top": True,
        "ytick.right": True,
        "lines.linewidth": 1.3,
        "lines.markersize": 4,
        "axes.prop_cycle": matplotlib.cycler(color=CYCLE),
        "axes.spines.top": True,
        "axes.spines.right": True,
        "legend.frameon": False,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "savefig.facecolor": "white",
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.03,
        "svg.fonttype": "path",
        "svg.hashsalt": "aixiv-portfolio",
        "pdf.fonttype": 42,
        "image.cmap": SEQ_CMAP,
        "axes.titlepad": 4,
        "figure.dpi": 100,
    })


apply_style()

PNG_DPI = 300
SHOW_TAGS = os.environ.get("FIG_NO_TAG", "0") != "1"


def panel_label(ax, letter, x=-0.02, y=1.02):
    ax.text(x, y, f"({letter})", transform=ax.transAxes, ha="right", va="bottom",
            fontsize=9)


def evidence_tag(fig, text):
    """Small grey footer stating the evidence class, placed below everything else
    when the figure is saved. Disable with FIG_NO_TAG=1."""
    fig._evidence_text = text


def _place_tag(fig):
    text = getattr(fig, "_evidence_text", None)
    if not (SHOW_TAGS and text):
        return
    fig.canvas.draw()
    bb = fig.get_tightbbox(fig.canvas.get_renderer())      # inches
    y = (bb.y0 - 0.04) / fig.get_figheight()
    x = bb.x0 / fig.get_figwidth()
    fig.text(x, y, text, ha="left", va="top", fontsize=6.0, color=OI["grey"],
             family="DejaVu Sans", transform=fig.transFigure)


def save(fig, outdir, stem):
    """Write SVG, PDF and PNG with reproducible metadata; return relative paths."""
    outdir = Path(outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    _place_tag(fig)
    paths = []
    for ext, meta in (("svg", {"Date": None, "Creator": "aiXiv figure portfolio"}),
                      ("pdf", {"CreationDate": None, "ModDate": None,
                               "Creator": "aiXiv figure portfolio", "Producer": None}),
                      ("png", {"Software": None})):
        p = outdir / f"{stem}.{ext}"
        kw = {"dpi": PNG_DPI} if ext == "png" else {}
        fig.savefig(p, format=ext, metadata=meta, **kw)
        paths.append(p)
    plt.close(fig)
    return paths


@dataclass
class Check:
    name: str
    passed: bool
    detail: str = ""


@dataclass
class FigureRecord:
    figure_id: str
    stem: str
    title: str
    statement: str            # theorem / definition / remark depicted
    evidence: list            # subset of EVIDENCE keys
    caption: str
    parameters: dict = field(default_factory=dict)
    checks: list = field(default_factory=list)
    interactive: str | None = None

    def check(self, name, condition, detail=""):
        self.checks.append(Check(name, bool(condition), detail))
        return bool(condition)

    @property
    def status(self):
        if not self.checks:
            return "no-automated-check"
        return "passed" if all(c.passed for c in self.checks) else "FAILED"

    def to_dict(self):
        d = asdict(self)
        d["validation_status"] = self.status
        return d


def write_records(outdir, aixiv_id, records, extra=None):
    outdir = Path(outdir)
    data = {"aixiv_id": aixiv_id, "figures": [r.to_dict() for r in records]}
    if extra:
        data.update(extra)
    (outdir / "figures.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    return data
