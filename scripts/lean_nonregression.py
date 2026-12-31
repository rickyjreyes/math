#!/usr/bin/env python3
"""Compare every Lean source under lean/ with a baseline revision.

  lean_nonregression.py BASE [HEAD]   HEAD defaults to the working tree

Fails if a baseline file or declaration is missing, or if any code token changed. Comments and
whitespace layout are ignored; new files and declarations are listed. This is a source comparison:
identical code has identical statements and proofs, but only a Lean build checks them.
"""
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|unsafe|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)\s+([^\s:({\[]+)", re.M)


def strip(text):
    """Drop -- and nested /- -/ comments, but not inside string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth:
            depth, i = (depth - 1, i + 2) if two == "-/" else (depth, i + 1)
        elif two == "--":
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        elif text[i] == '"' and text[i - 1:i + 2] != "'\"'":
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            out.append(text[i:end + 1])
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def code(text):
    """Code lines with indentation kept, since layout is significant in Lean."""
    return "\n".join(l.rstrip() for l in strip(text).split("\n") if l.strip())


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args]).decode("utf-8")


def tree(rev):
    if rev is None:
        names = [f for f in git("ls-files", "-z", "lean").split("\0") if f.endswith(".lean") and (ROOT / f).exists()]
        return {f: (ROOT / f).read_text(encoding="utf-8") for f in names}
    names = [f for f in git("ls-tree", "-r", "-z", "--name-only", rev, "lean").split("\0") if f.endswith(".lean")]
    return {f: git("show", f"{rev}:{f}") for f in names}


def compare(old, new):
    errors, notes, total = [], [], 0
    for f in sorted(old):
        before = code(old[f])
        names = Counter(DECL.findall(before))
        total += sum(names.values())
        if f not in new:
            errors.append(f"{f}: file removed")
            continue
        after = code(new[f])
        errors += [f"{f}: {k} {n} removed" for k, n in (names - Counter(DECL.findall(after)))]
        if before != after:
            errors.append(f"{f}: code changed")
        elif old[f] != new[f]:
            notes.append(f"{f}: comments only")
    notes += [f"{f}: new file" for f in sorted(set(new) - set(old))]
    return errors, notes, total


def main(argv):
    if not argv:
        print(__doc__, file=sys.stderr)
        return 2
    old, new = tree(argv[0]), tree(argv[1] if argv[1:] else None)
    errors, notes, total = compare(old, new)
    for n in notes:
        print("note:", n)
    for e in errors:
        print("CHANGED:", e, file=sys.stderr)
    print(f"{'FAIL' if errors else 'PASS'}: {len(old)} baseline Lean files, {total} declarations, {len(errors)} differences in code")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
