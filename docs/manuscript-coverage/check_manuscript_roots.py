"""Check every manuscript that has a theorem map (papers/*/theorem-map.json).

  maps     offline: map, verify.lean, manuscript labels and Lean source agree
  modules  print the Lean modules to build
  lean     run each verify.lean and reject any non-standard axiom (needs a built project)

PDFs are compiled and validated by scripts/build_pdfs.sh and scripts/manuscripts.py.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAPS = sorted(ROOT.glob("papers/*/theorem-map.json"))


def roots(path):
    return re.findall(r"^#print axioms (\S+)", path.read_text(encoding="utf-8"), flags=re.M)


def rows(path):
    return json.loads(path.read_text(encoding="utf-8"))


def maps():
    for path in MAPS:
        folder, entries = path.parent, rows(path)
        audit = folder / "verify.lean"
        assert sorted(roots(audit)) == sorted({e["name"] for e in entries}), f"{folder.name}: map and verify.lean differ"
        imports = set(re.findall(r"^import (\S+)", audit.read_text(encoding="utf-8"), flags=re.M))
        for e in entries:
            where = f"{folder.name}: {e['name']}"
            assert e["module"] in imports, f"{where}: module not imported by verify.lean"
            assert e["file"] == "lean/" + e["module"].replace(".", "/") + ".lean", f"{where}: file and module differ"
            source = (ROOT / e["file"]).read_text(encoding="utf-8")
            assert re.search(rf"^(?:theorem|lemma)\s+(?:\S+\.)?{re.escape(e['name'].rsplit('.', 1)[1])}\b", source, re.M), \
                f"{where}: not declared in {e['file']}"
            tex = (ROOT / e["manuscript"]).read_text(encoding="utf-8")
            # An unlabelled statement is identified by its printed heading instead.
            marker = "\\label{" + e["label"] + "}" if e["label"] else "[" + e["heading"] + "]"
            assert marker in tex, f"{where}: {marker} not in the manuscript"
        print(f"PASS map: {folder.name}, {len(entries)} rows")


def modules():
    print(" ".join(sorted({e["module"] for path in MAPS for e in rows(path)})))


def lean():
    for path in MAPS:
        audit = path.parent / "verify.lean"
        run = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT / "lean", text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout)
        if run.returncode or re.search(r"declaration uses 'sorry'|error:", run.stdout):
            raise SystemExit(f"{audit}: Lean error or sorry")
        for root in roots(audit):
            m = re.search(rf"'{re.escape(root)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", run.stdout)
            if not m:
                raise SystemExit(f"missing audit output: {root}")
            extra = {a.strip() for a in (m[1] or "").split(",") if a.strip()} - ALLOWED
            if extra:
                raise SystemExit(f"{root}: disallowed axioms {sorted(extra)}")
        print(f"PASS axioms: {path.parent.name}, {len(roots(audit))} declarations")


if __name__ == "__main__":
    {"maps": maps, "modules": modules, "lean": lean}[sys.argv[1]]()
