#!/usr/bin/env python3
"""Discover, validate and catalogue manuscripts. Never contacts aiXiv.

  list                 tab-separated: kind, source, public PDF name
  check                repository rules: titles, PDF layout, published catalogue
  verify [DIR]         validate every compiled PDF (needs pdfinfo and pdftotext)
  sync [DIR]           copy verified builds over the tracked canonical PDFs
  manifest COMMIT [DIR]  regenerate submission/ from verified builds and a source commit
  verify-manifest [DIR]  compare submission/manifest.json with the sources and builds

Every manuscript, published or not, has exactly one tracked PDF beside its LaTeX source.
preprints/ is only an index of the verified records in scripts/aixiv-batch/known-publications.json;
having a PDF in Git never marks a manuscript as published.
"""
import hashlib
import json
import re
import shutil
import subprocess
import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BATCH = ROOT / "scripts/aixiv-batch"
BUILD = ROOT / "dist/submission-ready"
LOGS = ROOT / ".build"
AUTHOR = "Richard J. Reyes"
# Internal equation, family, problem, registry and model-version identifiers.
IDENT = r"(?:E\d{1,3}|F\d{2}|M\d{1,2}[A-Z]?|S\d{3}|GC\d{1,3}|v\d+)"
IDENT_TITLE = re.compile(rf"\b{IDENT}\b")
IDENT_SLUG = re.compile(rf"(?:^|(?<=[-_])){IDENT}(?=$|[-_])", re.I)


class Problem(Exception):
    pass


def public_name(source):
    """Identifier-free PDF name, e.g. papers/e16-linear-x/main.tex -> linear-x."""
    p = Path(source)
    if p.parent == Path("."):
        raw = p.stem
    elif p.stem == "main":
        raw = p.parent.name
    else:
        raw = f"{p.parent.name}-{p.stem}"
    name = IDENT_SLUG.sub("", raw).replace("_", "-").lower()
    return re.sub(r"-{2,}", "-", name).strip("-")


def discover(root=ROOT):
    """All standalone LaTeX documents, including companions; new ones need no registration."""
    out = []
    for pattern in ("papers/*/*.tex", "compendium/*/*.tex", "overview.tex"):
        for f in sorted(root.glob(pattern)):
            if "\\documentclass" not in f.read_text(encoding="utf-8"):
                continue
            rel = f.relative_to(root).as_posix()
            top = rel.split("/")[0]
            kind = ("overview" if top == "overview.tex" else "compendium" if top == "compendium"
                    else "primary" if f.stem == "main" else "companion")
            out.append({"kind": kind, "source": rel, "name": public_name(rel)})
    names = [d["name"] for d in out]
    clash = {n for n in names if names.count(n) > 1}
    if clash:
        raise Problem(f"public PDF names collide: {sorted(clash)}")
    return out


def braced(text, start):
    depth = 0
    for i in range(start, len(text)):
        if text[i] in "{}" and text[i - 1] != "\\":
            depth += 1 if text[i] == "{" else -1
            if depth == 0:
                return text[start + 1:i]
    raise Problem("unbalanced braces")


def pdf_title(tex):
    """The declared pdftitle, with \\unichar escapes resolved."""
    m = re.search(r"pdftitle\s*=\s*\{", tex)
    if not m:
        return None
    raw = braced(tex, m.end() - 1)
    return re.sub(r'\\unichar\{"([0-9A-F]+)\}', lambda h: chr(int(h[1], 16)), raw)


def visible_title(tex):
    m = re.search(r"\\title(?:\[[^\]]*\])?\s*\{", tex)
    if not m:
        raise Problem("no \\title")
    return braced(tex, m.end() - 1)


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def publications():
    records = load(BATCH / "known-publications.json")
    for key, r in records.items():
        if (r.get("status") != "published" or not re.fullmatch(r"\d{4}\.\d{5}", r.get("aixiv_id", ""))
                or r.get("abs_url") != f"https://aixiv.online/abs/{r['aixiv_id']}"
                or not r.get("evidence") or not isinstance(r.get("version"), int)):
            raise Problem(f"unverified publication record: {key}")
    return records


def entries():
    """Toolkit metadata keyed by source path."""
    return {p["source"]: p for p in load(BATCH / "manifest.json")["papers"]}


def canonical_pdf(doc):
    """The one tracked PDF of a document, beside its source."""
    if doc["kind"] == "overview":
        return "overview.pdf"
    folder = Path(doc["source"]).parent.as_posix()
    return f"{folder}/paper.pdf" if doc["kind"] == "compendium" else f"{folder}/{doc['name']}.pdf"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def check():
    errors = []
    docs, meta, pubs = discover(), entries(), publications()
    for d in docs:
        tex = (ROOT / d["source"]).read_text(encoding="utf-8")
        declared = pdf_title(tex)
        if not declared:
            errors.append(f"{d['source']}: no pdftitle metadata")
        for label, t in (("title", visible_title(tex)), ("pdftitle", declared or "")):
            if IDENT_TITLE.search(t):
                errors.append(f"{d['source']}: internal identifier in {label}: {t!r}")
        e = meta.get(d["source"])
        if e and (e["title"] != declared or IDENT_TITLE.search(e["title"])):
            errors.append(f"{d['source']}: manifest title differs from the source: {e['title']!r}")
        if e and AUTHOR != e["authors"]:
            errors.append(f"{d['source']}: author")
    for s in set(meta) - {d["source"] for d in docs}:
        errors.append(f"manifest names a missing source: {s}")
    ids = {e["id"] for e in meta.values()}
    errors += [f"publication record without manuscript: {k}" for k in pubs if k not in ids]
    allowed = {canonical_pdf(d): d for d in docs}
    tracked = {f for f in git("ls-files", "-z").decode().split("\0")
               if f.lower().endswith(".pdf") and (ROOT / f).exists()}
    # A supplementary PDF with no LaTeX source must be listed here to be kept.
    listed = set(load(ROOT / "papers/supplementary-pdfs.json"))
    errors += [f"tracked PDF is not a canonical manuscript PDF: {f}" for f in sorted(tracked - set(allowed) - listed)]
    errors += [f"canonical PDF missing from Git: {f}" for f in sorted(set(allowed) - tracked)]
    copies = {}
    for f in sorted(tracked):
        copies.setdefault(sha256(ROOT / f), []).append(f)
    errors += [f"identical PDFs: {fs}" for fs in copies.values() if len(fs) > 1]
    pinned = {r["source"]: r for r in load(ROOT / "submission/manifest.json")["manuscripts"]}
    for f in sorted(set(allowed) & tracked):
        src = allowed[f]["source"]
        for where, r in (("submission", pinned.get(src)), ("toolkit", meta.get(src))):
            if r and r["pdf_sha256"] != sha256(ROOT / f):
                errors.append(f"{f}: differs from the {where} manifest checksum")
    return errors, f"{len(docs)} documents, {len(tracked)} tracked PDFs, {len(pubs)} publication records"


def words(s):
    s = unicodedata.normalize("NFKD", s).casefold()
    return re.sub(r"[^a-z0-9]+", "", s)


def pdf_text(path, *opts):
    return subprocess.check_output(["pdftotext", *opts, str(path), "-"]).decode()


def pdf_info(path):
    raw = subprocess.check_output(["pdfinfo", str(path)]).decode()
    return dict((k.strip(), v.strip()) for k, v in (l.split(":", 1) for l in raw.splitlines() if ":" in l))


def verify(build):
    errors, docs = [], discover()
    for d in docs:
        pdf, src = build / f"{d['name']}.pdf", d["source"]
        if not pdf.is_file():
            errors.append(f"{src}: not compiled")
            continue
        tex = (ROOT / src).read_text(encoding="utf-8")
        title, info = pdf_title(tex) or "", pdf_info(pdf)
        if info.get("Title") != title:
            errors.append(f"{src}: embedded title {info.get('Title')!r} is not {title!r}")
        if info.get("Author") != AUTHOR:
            errors.append(f"{src}: embedded author {info.get('Author')!r}")
        first = words(pdf_text(pdf, "-l", "1"))
        # Superscripts are extracted out of order, so compare the title word by word, in order.
        at = 0
        for w in filter(None, map(words, re.split(r"[\s–-]+", title))):
            at = first.find(w, at)
            if at < 0:
                if len(w) > 2:
                    errors.append(f"{src}: title word {w!r} not visible on page 1")
                at = 0
        if words(AUTHOR) not in first:
            errors.append(f"{src}: author not visible on page 1")
        log = LOGS / d["name"] / "final.log"
        text = log.read_text(errors="replace") if log.is_file() else "undefined (log missing)"
        for bad in re.findall(r".*(?:undefined|multiply defined|Missing character|File `[^']*' not found).*", text):
            errors.append(f"{src}: {bad.strip()}")
        if "??" in pdf_text(pdf):
            errors.append(f"{src}: unresolved reference marker")
        target = ROOT / canonical_pdf(d)
        if not target.is_file() or sha256(target) != sha256(pdf):
            errors.append(f"{canonical_pdf(d)}: missing or out of date; run the PDF workflow on this branch"
                          " to refresh it, or build_pdfs.sh and manuscripts.py sync")
    extra = {p.stem for p in build.glob("*.pdf")} - {d["name"] for d in docs}
    errors += [f"unexpected build output: {n}.pdf" for n in sorted(extra)]
    return errors, f"{len(docs)} compiled PDFs"


def sync(build):
    for d in discover():
        shutil.copyfile(build / f"{d['name']}.pdf", ROOT / canonical_pdf(d))
        print("updated", canonical_pdf(d))


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def action(doc, pub, title, revision=None):
    if pub and revision:
        return f"revision of existing publication: {revision}"
    if pub and pub["title"] != title:
        return "revision of existing publication: corrects the public title"
    if pub:
        return "revision of existing publication, optional: only the embedded PDF metadata changed"
    return "new submission" if doc["kind"] == "primary" else "none: supporting document, not a separate submission"


def rows(commit, build):
    meta, pubs, out = entries(), publications(), []
    for d in discover():
        e = meta.get(d["source"])
        if not e:  # compiled and validated, but not yet prepared for submission
            print(f"note: {d['source']} has no submission metadata in scripts/aixiv-batch/manifest.json")
            continue
        if git("show", f"{commit}:{d['source']}") != (ROOT / d["source"]).read_bytes():
            raise Problem(f"{d['source']}: differs from commit {commit}")
        pub, pdf = pubs.get(e["id"]), build / f"{d['name']}.pdf"
        out.append({
            "id": e["id"], "kind": d["kind"],
            "previous_title": e["previous_title"], "corrected_title": e["title"],
            "canonical_pdf": canonical_pdf(d),
            "submission_pdf": f"{d['name']}.pdf", "source": d["source"],
            "aixiv_id": pub and pub["aixiv_id"],
            "external_version": pub and pub["version"], "external_title": pub and pub["title"],
            "external_url": pub and pub["abs_url"],
            "source_commit": commit, "pdf_sha256": sha256(pdf), "pages": int(pdf_info(pdf)["Pages"]),
            "compilation_status": "compiled and validated",
            "action": action(d, pub, e["title"], e.get("revision_action")), "author_review_flags": e["hold_reasons"],
        })
    return out


def cell(s):
    return str(s).replace("|", "\\|")


def render(data):
    lines = ["# Submission-ready manuscripts", "",
             "Generated by `scripts/manuscripts.py manifest`; do not edit by hand. Nothing here has been uploaded:"
             " every aiXiv submission and revision is made manually by the author.", "",
             f"Corrected source commit: `{data['source_commit']}`. Full records, including review flags, are in"
             " [manifest.json](manifest.json).", "",
             "Each PDF is kept in Git beside its LaTeX source; the links below open it.", ""]
    heads = (("Revise an existing publication", "revision of existing publication:"),
             ("Optional revisions (title already correct)", "revision of existing publication, optional"), ("New submissions", "new"), ("Supporting documents", "none"))
    for head, key in heads:
        if not any(r["action"].startswith(key) for r in data["manuscripts"]):
            continue
        lines += [f"## {head}", "", "| Corrected title | Previous title | PDF | aiXiv record | SHA-256 |", "|---|---|---|---|---|"]
        for r in data["manuscripts"]:
            if not r["action"].startswith(key):
                continue
            same = r["previous_title"] == r["corrected_title"]
            ext = f"[{r['aixiv_id']}]({r['external_url']}), version {r['external_version']}" if r["aixiv_id"] else "none recorded"
            name = f"[`{r['submission_pdf']}`](../{r['canonical_pdf']})"
            flag = " (review flag)" if r["author_review_flags"] else ""
            lines.append(f"| {cell(r['corrected_title'])}{flag} | {'unchanged' if same else cell(r['previous_title'])} |"
                         f" {name} | {ext} | `{r['pdf_sha256']}` |")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def render_preprints(data):
    lines = ["# Published preprints", "",
             "Generated by `scripts/manuscripts.py manifest`; do not edit by hand.", "",
             "This is an index of the manuscripts with a verified aiXiv publication record. It holds no PDFs: each"
             " link opens the canonical PDF beside its LaTeX source in `papers/`. That PDF is the **latest local"
             " version** and may differ from the file on aiXiv; follow the aiXiv link for the published one. All"
             " manuscripts, published or not, are listed in the [catalogue](../CONTENTS.md) and the"
             " [submission guide](../submission/README.md).", "",
             "| Manuscript (local revision) | Currently on aiXiv | Title on aiXiv | Notes |", "|---|---|---|---|"]
    for r in data["manuscripts"]:
        if r["aixiv_id"]:
            title = "same" if r["external_title"] == r["corrected_title"] else f"`{cell(r['external_title'])}`"
            lines.append(f"| [{cell(r['corrected_title'])}](../{r['canonical_pdf']}) | [{r['aixiv_id']}]({r['external_url']}),"
                         f" version {r['external_version']} | {title} |"
                         f" [notes](../{Path(r['source']).parent}/README.md) |")
    return "\n".join(lines) + "\n"


def pin_toolkit(commit, build):
    """Point the submission toolkit at the corrected sources and the validated PDFs."""
    path, docs = BATCH / "manifest.json", {d["source"]: d for d in discover()}
    data = load(path)
    data["commit"] = commit
    for p in data["papers"]:
        name = docs[p["source"]]["name"]
        p["source_sha"] = git("rev-parse", f"{commit}:{p['source']}").decode().strip()
        for old in ("pdf", "pdf_sha", "public_name", "pdf_sha256"):
            p.pop(old, None)
        p["public_name"], p["pdf"] = name, canonical_pdf(docs[p["source"]])
        p["pdf_sha256"] = sha256(build / f"{name}.pdf")
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def write_manifest(commit, build):
    commit = git("rev-parse", f"{commit}^{{commit}}").decode().strip()
    pin_toolkit(commit, build)
    data = {"source_commit": commit, "author": AUTHOR, "orcid": "0009-0005-5975-8718",
            "requested_license": "CC BY-NC-ND 4.0", "manuscripts": rows(commit, build)}
    out = ROOT / "submission"
    out.mkdir(exist_ok=True)
    (out / "manifest.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (out / "README.md").write_text(render(data), encoding="utf-8")
    (ROOT / "preprints/README.md").write_text(render_preprints(data), encoding="utf-8")
    print(f"wrote submission/ and preprints/README.md for {len(data['manuscripts'])} documents")


def verify_manifest(build):
    data = load(ROOT / "submission/manifest.json")
    fresh = rows(data["source_commit"], build)
    errors = [f"{a['id']}: {k} is {a[k]!r}, built {b[k]!r}"
              for a, b in zip(data["manuscripts"], fresh) for k in b if a.get(k) != b[k]]
    toolkit = load(BATCH / "manifest.json")
    if toolkit["commit"] != data["source_commit"]:
        errors.append("the toolkit manifest pins a different commit")
    for r, p in ((r, p) for r in data["manuscripts"] for p in toolkit["papers"] if p["id"] == r["id"]):
        if p["pdf_sha256"] != r["pdf_sha256"] or p["pdf"] != r["canonical_pdf"] \
                or f"{p['public_name']}.pdf" != r["submission_pdf"]:
            errors.append(f"{r['id']}: the toolkit manifest pins a different PDF")
    if len(data["manuscripts"]) != len(fresh):
        errors.append("manuscript count differs")
    if (ROOT / "submission/README.md").read_text(encoding="utf-8") != render(data):
        errors.append("submission/README.md is stale")
    if (ROOT / "preprints/README.md").read_text(encoding="utf-8") != render_preprints(data):
        errors.append("preprints/README.md is stale")
    return errors, f"{len(fresh)} manifest records"


def main(argv):
    cmd = argv[0] if argv else ""
    if cmd == "list":
        for d in discover():
            print(d["kind"], d["source"], d["name"], sep="\t")
        return 0
    rest = argv[1:]
    if cmd == "manifest" and rest:
        write_manifest(rest[0], Path(rest[1]) if rest[1:] else BUILD)
        return 0
    build = Path(rest[0]).resolve() if rest else BUILD
    if cmd == "sync":
        sync(build)
        return 0
    if cmd not in ("check", "verify", "verify-manifest"):
        print(__doc__, file=sys.stderr)
        return 2
    errors, summary = check() if cmd == "check" else verify(build) if cmd == "verify" else verify_manifest(build)
    for e in errors:
        print("ERROR:", e, file=sys.stderr)
    print(f"{'FAIL' if errors else 'PASS'} {cmd}: {summary}, {len(errors)} errors")
    return bool(errors)


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Problem as e:
        sys.exit(f"ERROR: {e}")
