"""Check that Lean declaration names cited in a manuscript occur in the Lean source.

This is a textual existence check at a pinned revision, not a kernel build.
It guards dependency-graph figures against misspelled or invented names.
"""
from __future__ import annotations

import os
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MATH_ROOT = HERE.parents[1]
_PVNP_CANDIDATES = [os.environ.get("PVNP_ROOT", ""), str(MATH_ROOT.parent / "rickyjreyes" / "pvnp"),
                    str(MATH_ROOT.parent / "pvnp"), str(MATH_ROOT.parent / "PVNP")]


def pvnp_root():
    for c in _PVNP_CANDIDATES:
        if c and (Path(c) / "lean").is_dir():
            return Path(c)
    return None


def _lean_text(root):
    return {p: p.read_text(errors="ignore") for p in Path(root).rglob("*.lean")
            if ".lake" not in p.parts}


_cache = {}

DECL = r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom)"


def find_declarations(names, repo="math"):
    """Return {name: [files]} for each dotted Lean name (matching its last component
    declared in a file that also mentions the leading namespace component)."""
    root = MATH_ROOT / "lean" if repo == "math" else (pvnp_root() / "lean" if pvnp_root() else None)
    if root is None:
        return None
    key = str(root)
    if key not in _cache:
        _cache[key] = _lean_text(root)
    files = _cache[key]
    out = {}
    for name in names:
        parts = name.split(".")
        last = re.escape(parts[-1])
        pat = re.compile(rf"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                         rf"{DECL}\s+(?:[\w.]*\.)?{last}\b")
        hits = []
        for p, txt in files.items():
            if pat.search(txt):
                if len(parts) == 1 or any(q in txt for q in parts[:-1]):
                    hits.append(str(p.relative_to(root.parent)))
        out[name] = hits
    return out


def reference_graph(names, files, repo="math"):
    """Textual dependency edges among the given short declaration names.

    For each name, the body is the text from its declaration keyword to the next
    top-level declaration in the same file; an edge (u, v) means the body of v
    mentions u as a whole identifier.  Returns (edges, found) where found maps
    each name to the file it was found in."""
    root = MATH_ROOT if repo == "math" else pvnp_root()
    if root is None:
        return None, {}
    bodies, found = {}, {}
    top = re.compile(rf"(?m)^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*{DECL}\s+([\w.']+)")
    for f in files:
        txt = (Path(root) / f).read_text(errors="ignore")
        txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        txt = re.sub(r"--[^\n]*", "", txt)
        ms = list(top.finditer(txt))
        for i, m in enumerate(ms):
            short = m.group(1).split(".")[-1]
            if short in names and short not in bodies:
                end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
                bodies[short] = txt[m.end():end]
                found[short] = f
    edges = []
    for v, body in bodies.items():
        for u in names:
            if u != v and u in bodies and re.search(rf"(?<![\w.']){re.escape(u)}(?![\w'])", body):
                edges.append((u, v))
    return edges, found


def unchanged_since(rev, files, head=None, repo="math"):
    """True/False if `files` are byte-identical between `rev` and the pinned revision
    (fetching `rev` shallowly if needed); None if `rev` cannot be obtained."""
    import subprocess
    from .registry import MATH_REV, PVNP_REV
    head = head or (MATH_REV if repo == "math" else PVNP_REV)
    root = str(MATH_ROOT if repo == "math" else pvnp_root())
    have = subprocess.run(["git", "-C", root, "cat-file", "-e", f"{rev}^{{commit}}"],
                          capture_output=True).returncode == 0
    if not have:
        subprocess.run(["git", "-C", root, "fetch", "-q", "--depth=1", "origin", rev],
                       capture_output=True)
        if subprocess.run(["git", "-C", root, "cat-file", "-e", f"{rev}^{{commit}}"],
                          capture_output=True).returncode != 0:
            return None
    r = subprocess.run(["git", "-C", root, "diff", "--quiet", rev, head, "--", *files],
                       capture_output=True)
    return r.returncode == 0


def blob_hash(path, rev=None, repo="math"):
    """Git blob id of `path` (repository-relative) at `rev` (default: the pinned revision)."""
    import subprocess
    from .registry import MATH_REV, PVNP_REV
    root = MATH_ROOT if repo == "math" else pvnp_root()
    r = subprocess.run(["git", "-C", str(root), "rev-parse", f"{rev or (MATH_REV if repo == 'math' else PVNP_REV)}:{path}"],
                       capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None
