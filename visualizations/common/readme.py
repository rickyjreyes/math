"""Render README.md and captions.md for one manuscript from its figure records."""
from __future__ import annotations

from pathlib import Path

from .registry import PAPERS, paper_dir_name
from .style import EVIDENCE

REPO_URL = {"rickyjreyes/math": "https://github.com/rickyjreyes/math",
            "rickyjreyes/PVNP": "https://github.com/rickyjreyes/PVNP"}


def _fmt_params(p):
    if not p:
        return "none"
    return ", ".join(f"`{k} = {v}`" for k, v in p.items())


def md_text(s):
    """LaTeX text macros outside math -> Markdown (math stays as $...$ for GitHub)."""
    import re
    s = re.sub(r"\\texttt\{((?:[^{}]|\\_)*)\}", lambda m: "`" + m.group(1).replace("\\_", "_") + "`", s)
    s = re.sub(r"\\emph\{([^{}]*)\}", r"*\1*", s)
    return s


def render(paper_dir, aixiv_id, records, notes):
    meta = PAPERS[aixiv_id]
    d = Path(paper_dir)
    name = paper_dir_name(aixiv_id)
    src_url = f"{REPO_URL[meta['repo']]}/blob/{meta['rev']}/{meta['local_source']}"
    L = []
    L.append(f"# Figures for aiXiv:{aixiv_id}")
    L.append("")
    L.append(f"**{meta['title']}** — Richard J. Reyes")
    L.append("")
    L.append(f"- Published record: <https://aixiv.online/abs/{aixiv_id}> (version {meta['version']} "
             f"read on 2027-01-01; PDF SHA-256 `{meta['pdf_sha256'][:16]}…`"
             + (f", source SHA-256 `{meta['src_sha256'][:16]}…`" if meta["src_sha256"] else "") + ")")
    L.append(f"- Source used: [`{meta['repo']}` @ `{meta['rev'][:12]}` : `{meta['local_source']}`]({src_url}); "
             f"comparison with the published file: {meta['source_match']}.")
    L.append("- These figures are companion material. They do not modify the manuscript or its "
             "publication record.")
    L.append("")
    L.append("## Central contribution")
    L.append("")
    L.append(notes["contribution"])
    L.append("")
    L.append("## Assumptions and domain")
    L.append("")
    for a in notes["assumptions"]:
        L.append(f"- {a}")
    L.append("")
    L.append("## Figures")
    L.append("")
    L.append("| Figure | Depicts | Evidence class | Validation |")
    L.append("|---|---|---|---|")
    for r in records:
        st = r.statement.replace("|", "\\|")
        L.append(f"| [{r.figure_id}](figures/{r.stem}.svg) | {st} | "
                 f"{', '.join(r.evidence)} | {r.status} |")
    L.append("")
    for r in records:
        L.append(f"### {r.figure_id}: {r.title}")
        L.append("")
        L.append(f"![{r.title}](figures/{r.stem}.png)")
        L.append("")
        L.append(f"Files: [`{r.stem}.svg`](figures/{r.stem}.svg) · [`{r.stem}.pdf`](figures/{r.stem}.pdf) · "
                 f"[`{r.stem}.png`](figures/{r.stem}.png)"
                 + (f" · interactive: [`{r.interactive}`]({r.interactive})" if r.interactive else ""))
        L.append("")
        L.append(f"- **Statement depicted:** {r.statement}")
        L.append(f"- **Evidence class:** " + "; ".join(EVIDENCE[e] for e in r.evidence))
        L.append(f"- **Parameters:** {_fmt_params(r.parameters)}")
        if r.checks:
            L.append("- **Automated checks:**")
            for c in r.checks:
                L.append(f"  - {'PASS' if c.passed else 'FAIL'}: {c.name} ({c.detail})")
        else:
            L.append("- **Automated checks:** none (diagram transcribed from the manuscript; "
                     "reviewed by hand against the cited statements).")
        L.append("")
        L.append(f"**Caption.** {md_text(r.caption)}")
        L.append("")
    L.append("## Scope and limitations")
    L.append("")
    for s in notes["scope"]:
        L.append(f"- {s}")
    L.append("")
    if notes.get("formal"):
        L.append("## Formal verification status")
        L.append("")
        L.append(notes["formal"])
        L.append("")
    L.append("## Reproduction")
    L.append("")
    L.append("```bash")
    L.append("pip install -r visualizations/requirements.txt")
    L.append(f"python visualizations/papers/{name}/make_figures.py")
    L.append("```")
    L.append("")
    L.append("The script regenerates every file in `figures/`, reruns the automated checks and "
             "rewrites `figures.json`. No network access is needed."
             + (" " + notes["repro_extra"] if notes.get("repro_extra") else ""))
    L.append("")
    (d / "README.md").write_text("\n".join(L) + "\n")

    C = [f"# Captions for aiXiv:{aixiv_id}", "",
         "Captions use LaTeX math notation and can be pasted into a manuscript.", ""]
    for r in records:
        C.append(f"**Figure {r.figure_id}.** {r.caption}")
        C.append("")
    (d / "captions.md").write_text("\n".join(C) + "\n")
