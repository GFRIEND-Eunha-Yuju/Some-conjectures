"""Check the published records. --rebuild also compiles and replays in a fresh directory."""
from pathlib import Path
from graphlib import TopologicalSorter
import hashlib, json, os, subprocess, sys, tempfile

os.chdir(Path(__file__).resolve().parent)
manifest = json.loads(Path("evidence/manifest.json").read_text())
order = list(TopologicalSorter({m: d["imports"] for m,d in manifest.items()}).static_order())
assert len(order) == len(manifest)
def source(m):
    return Path(*m.split(".")).with_suffix(".lean")

for m in order:
    d = manifest[m]
    assert hashlib.sha256(source(m).read_bytes()).hexdigest() == d["source"], m
    log = Path("evidence/build",m+".log").read_text()
    assert "RESULT=0" in log.splitlines() and "sorryAx" not in log, m
    record = Path("evidence/replay",m+".txt")
    if record.exists():
        replay = record.read_text()
        assert json.loads(replay.splitlines()[0]) == [d["source"],d["olean"]], m
    else:
        replay = Path("evidence/replay/Baker.log").read_text()
        assert "ALL 26 MODULES PASSED" in replay and d["source"] in log, m
    assert "replaying "+m in replay.splitlines() and "RESULT=0" in replay.splitlines(), m
entry = Path("evidence/build/Q475.Unconditional.log").read_text()
assert "'Q475.perfect_dagger_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]" in entry
print("Checked",len(order),"source files and recorded results.",flush=True)
if "--rebuild" in sys.argv:
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        out = Path(tmp).resolve()
        os.environ["LEAN_PATH"] = str(out)+os.pathsep+os.environ["LEAN_PATH"]
        for m in order:
            obj = out/source(m).with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True,parents=True)
            subprocess.run(["lean","-j2","-o",str(obj),str(source(m))],check=True)
        for m in reversed(order):
            subprocess.run(["leanchecker","-v",m],check=True)
        print("Rebuilt and replayed",len(order),"modules.")
