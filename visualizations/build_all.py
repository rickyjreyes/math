"""Aggregate (and optionally rebuild) the figures of all 17 manuscripts.

    python visualizations/build_all.py            # aggregate existing figures.json into the manifest
    python visualizations/build_all.py --run      # rerun every make_figures.py first, then aggregate

Writes visualizations/manifest.json and visualizations/manifest.csv: one row per figure with its
manuscript, depicted statement, source revision, reproduction command, evidence classes, output files
and validation status.  Exits with status 1 if a figure failed a check or an output file is missing.
"""
import csv
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from common.registry import PAPERS, MATH_REPO, MATH_REV, PVNP_REPO, PVNP_REV, paper_dir_name  # noqa: E402

FORMATS = ("svg", "pdf", "png")


def run_all():
    for aid in PAPERS:
        script = HERE / "papers" / paper_dir_name(aid) / "make_figures.py"
        t0 = time.time()
        res = subprocess.run([sys.executable, str(script)], capture_output=True, text=True)
        print(f"{aid}: exit {res.returncode} ({time.time() - t0:.0f} s)")
        if res.returncode:
            print(res.stderr[-3000:])
            sys.exit(1)


def aggregate():
    rows, problems = [], []
    for aid, meta in PAPERS.items():
        d = HERE / "papers" / paper_dir_name(aid)
        data = json.loads((d / "figures.json").read_text())
        assert data["aixiv_id"] == aid
        for f in data["figures"]:
            files = {fmt: f"papers/{d.name}/figures/{f['stem']}.{fmt}" for fmt in FORMATS}
            missing = [p for p in files.values() if not (HERE / p).exists()]
            if f.get("interactive") and not (d / f["interactive"]).exists():
                missing.append(f"papers/{d.name}/{f['interactive']}")
            if missing:
                problems.append(f"{f['figure_id']}: missing {missing}")
            if f["validation_status"] == "FAILED":
                problems.append(f"{f['figure_id']}: failed checks " +
                                "; ".join(c["name"] for c in f["checks"] if not c["passed"]))
            rev = MATH_REV if meta["repo"] == MATH_REPO else PVNP_REV
            rows.append(dict(
                figure_id=f["figure_id"], aixiv_id=aid, aixiv_version=meta["version"], manuscript=meta["title"],
                figure_title=f["title"], statement=f["statement"], evidence=f["evidence"],
                source_repository=meta["repo"], source_revision=rev, manuscript_source=meta["local_source"],
                source_match=meta["source_match"],
                command=f"python visualizations/papers/{d.name}/make_figures.py",
                files=files, interactive=(f"papers/{d.name}/{f['interactive']}" if f.get("interactive") else None),
                validation_status=f["validation_status"], checks_passed=sum(c["passed"] for c in f["checks"]),
                checks_total=len(f["checks"]), figures_revision_note="generated from the repository state in which this manifest is committed"))
    return rows, problems


INTRO = """# Publication figures for 17 aiXiv manuscripts

Companion figures for the aiXiv manuscripts by Richard J. Reyes listed below. Each manuscript has a directory
under [`papers/`](papers) with a reproducible `make_figures.py`, figures in SVG, vector PDF and 300 dpi PNG,
academic captions (`captions.md`), a README that records the mathematical basis, assumptions, parameters and
automated checks, and a machine-readable `figures.json`. [`manifest.json`](manifest.json) and
[`manifest.csv`](manifest.csv) list every figure with its manuscript, depicted statement, source revision,
reproduction command, evidence class and validation status.

These files are companion material only. No manuscript, aiXiv record, `papers/`, `preprints/` or `submission/`
file was changed, and no new version of any manuscript was published.

## Scientific-integrity conventions

- Each figure depicts statements that the manuscript proves, at the stated hypotheses, domains and boundary
  conditions. Theorem statements are quoted or paraphrased without strengthening. Scope limits (for example
  "no uniqueness is asserted", "linear statement only", "does not separate P from NP") appear in the captions
  and in each README.
- Each figure carries an evidence footer and is classified in the manifest:
  - **analytical**: an exact formula or identity from the manuscript, evaluated;
  - **numerical**: a computation that illustrates a stated result and is not part of any proof;
  - **finite-check**: an exhaustive computation on small instances, which is not a proof;
  - **illustrative**: an explicit example or schematic chosen for exposition;
  - **formalized**: the structure of Lean 4 declarations cited by the manuscript.
- Illustrative parameter values are labelled as such. No numerical value is asserted without an automated check
  against the manuscript's formula or an independent computation; the checks and their outcomes are listed in
  each README and in `figures.json`.
- Lean correspondence figures verify that every cited declaration exists in the pinned sources and that those
  files are unchanged since the manuscript's source commit. They do not rerun the Lean kernel; the CI runs cited
  in the manuscripts are referenced. Lean verification is never presented as physical or experimental validation.
- No decorative or generated imagery is used. Diagrams are drawn from the statements and citations in the LaTeX
  sources.

## Design

Computer Modern mathematics (matplotlib mathtext), white backgrounds, the Okabe-Ito colour-blind-safe palette for
categories, `cividis` for sequential data, `PuOr_r` for diverging data and `twilight_shifted` for phase.
Fonts are embedded in the PDFs as TrueType (Type 42). Single-column figures are 3.5 in wide and double-column
figures 7.2 in.

## Interactive demos

Three self-contained HTML pages, which use no network access or external libraries. Each is checked in headless
Chromium against the Python computation during the build:

{demos}

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/build_all.py --run
```

`build_all.py --run` reruns every `make_figures.py` and then rebuilds the manifest. Without `--run` it only
aggregates. Any single manuscript can be rebuilt with its own command (see the table). The PVNP manuscripts
(aiXiv:2701.00012, 2701.00016, 2701.00090) need a read-only checkout of `rickyjreyes/PVNP` at the revision
recorded in `common/registry.py`, either next to this repository (`../PVNP`) or in `$PVNP_ROOT`. Interactive-demo
checks need Node.js with Playwright and Chromium. The numerical time integrations use an ETDRK4 Fourier
pseudo-spectral scheme whose phi-function contour integrals use the full circle, which complex (dispersive)
linear symbols require.

## Figures by manuscript

| aiXiv | Manuscript | Figures | Checks | Status | Directory |
|---|---|---|---|---|---|
"""


def write_readme(rows):
    by = {}
    for r in rows:
        by.setdefault(r["aixiv_id"], []).append(r)
    lines = []
    for aid, meta in PAPERS.items():
        rs = by[aid]
        st = "all passed" if all(r["validation_status"] == "passed" for r in rs) else \
            ", ".join(sorted({r["validation_status"] for r in rs}))
        lines.append(f"| [{aid}v{meta['version']}](https://aixiv.online/abs/{aid}) | {meta['title']} | {len(rs)} | "
                     f"{sum(r['checks_passed'] for r in rs)}/{sum(r['checks_total'] for r in rs)} | {st} | "
                     f"[`{paper_dir_name(aid)}`](papers/{paper_dir_name(aid)}/README.md) |")
    demos = "\n".join(f"- [`{r['interactive']}`]({r['interactive']}) ({r['aixiv_id']}: {r['statement']})"
                      for r in rows if r["interactive"])
    total = (f"\n{len(rows)} figures in total; {sum(r['checks_passed'] for r in rows)} of "
             f"{sum(r['checks_total'] for r in rows)} automated checks pass.\n")
    (HERE / "README.md").write_text(INTRO.replace("{demos}", demos) + "\n".join(lines) + "\n" + total)


def main():
    if "--run" in sys.argv:
        run_all()
    rows, problems = aggregate()
    manifest = dict(
        description="Publication figures for 17 aiXiv manuscripts by Richard J. Reyes; one entry per figure.",
        repositories={MATH_REPO: MATH_REV, PVNP_REPO: PVNP_REV},
        evidence_classes={"analytical": "exact formula or identity stated in the manuscript",
                          "numerical": "computation illustrating a stated result; not part of any proof",
                          "formalized": "structure of Lean 4 declarations cited by the manuscript (no kernel run here)",
                          "illustrative": "explicit example or schematic chosen for exposition",
                          "finite-check": "exhaustive computation on small instances; not a proof"},
        manuscripts=len(PAPERS), figures=len(rows),
        status_counts={s: sum(r["validation_status"] == s for r in rows) for s in sorted({r["validation_status"] for r in rows})},
        entries=rows)
    (HERE / "manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    cols = ["figure_id", "aixiv_id", "aixiv_version", "statement", "evidence", "source_repository", "source_revision",
            "manuscript_source", "command", "svg", "pdf", "png", "interactive", "validation_status", "checks_passed", "checks_total"]
    with open(HERE / "manifest.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=cols)
        w.writeheader()
        for r in rows:
            w.writerow({**{k: r[k] for k in cols if k in r}, "evidence": ";".join(r["evidence"]),
                        **{fmt: r["files"][fmt] for fmt in FORMATS}, "interactive": r["interactive"] or ""})
    write_readme(rows)
    print(f"{len(rows)} figures from {len(PAPERS)} manuscripts; status {manifest['status_counts']}")
    for p in problems:
        print("PROBLEM:", p)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
