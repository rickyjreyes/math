"""Fetch pinned historical inputs only. No GWTC-7 access."""
from pathlib import Path
import hashlib,json,urllib.request
manifest=json.loads(Path("sources.json").read_text())
Path("inputs").mkdir(exist_ok=True)
for f in manifest["inputs"]:
    out=Path("inputs")/Path(f["path"]).name
    if not out.exists():
        url="https://raw.githubusercontent.com/rickyjreyes/{}/{}/{}".format(f["repo"],manifest["pins"][f["repo"]],f["path"])
        with urllib.request.urlopen(url,timeout=120) as req:
            data=req.read()
    else:
        data=out.read_bytes()
    data=data.replace(b"\r\n",b"\n")
    assert hashlib.sha256(data).hexdigest()==f["sha256_lf"],out
    if not out.exists(): out.write_bytes(data)
    print(out,"OK")
