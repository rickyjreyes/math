"""Helpers for the PVNP manuscripts: theorem-map.json correspondence checks (read-only clone)."""
import json
import re
from pathlib import Path

from .lean_check import pvnp_root, unchanged_since

DECL = r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom|noncomputable def)"


def theorem_map(paper_dir):
    root = pvnp_root()
    p = Path(root) / "pvnp" / "papers" / paper_dir / "theorem-map.json"
    return json.loads(p.read_text())


def check_theorem_map(paper_dir):
    """Return (entries, missing, files, commits, unchanged) for a manuscript's theorem map.

    A declaration counts as present if its last name component is declared in the listed
    file (at the pinned clone revision) and every enclosing namespace component appears in
    that file.  `unchanged` maps each cited source commit to whether the listed files are
    byte-identical between it and the pinned revision."""
    root = Path(pvnp_root())
    entries = theorem_map(paper_dir)
    missing, files, commits = [], set(), set()
    for e in entries:
        f = root / e["file"]
        files.add(e["file"])
        commits.add(e.get("source_commit"))
        txt = f.read_text(errors="ignore") if f.exists() else ""
        parts = e["name"].split(".")
        last = re.escape(parts[-1])
        pat = re.compile(rf"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                         rf"{DECL}\s+(?:[\w.]*\.)?{last}\b")
        if not (pat.search(txt) and all(q in txt for q in parts[1:-1])):
            missing.append(e["name"])
    unchanged = {c: unchanged_since(c, sorted(files), repo="pvnp") for c in commits if c}
    return entries, missing, sorted(files), sorted(c for c in commits if c), unchanged
