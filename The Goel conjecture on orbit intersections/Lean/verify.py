"""Run from the Lean directory with Python 3.11+."""
from pathlib import Path
import graphlib, hashlib, json, os, subprocess, sys, tarfile
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
os.chdir(Path(__file__).resolve().parent)
graph = json.loads(Path('build-graph.json').read_text())
records = json.loads(Path('evidence/replay.json').read_text())
geometry = json.loads(Path('deps.json').read_text())
assert set(graph) == set(records) and len(graph) == 5381
def path(name):
    return Path(*name.split('.')).with_suffix('.lean')
def check(name, data):
    h, status, message = records[name]
    assert hashlib.sha256(data).hexdigest() == h and status == 0, name
    assert 'replaying '+name in message.splitlines(), name
with tarfile.open('actualsources.tgz','r|gz') as archive:
    remaining = set(geometry)
    for entry in archive:
        name = entry.name[:-5].replace('/','.')
        assert name in remaining and entry.name == path(name).as_posix() and entry.isfile()
        remaining.remove(name)
        data = archive.extractfile(entry).read()
        check(name, data)
        if '--check' not in sys.argv:
            p = path(name)
            p.parent.mkdir(parents=True, exist_ok=True)
            if p.exists():
                assert p.read_bytes() == data, p
            else:
                p.write_bytes(data)
    assert not remaining
for name in graph.keys() - geometry.keys():
    check(name, path(name).read_bytes())
order = list(graphlib.TopologicalSorter(graph).static_order())
assert set(order) == set(records)
print('Checked source digests and recorded replay status for',len(order),'modules',flush=True)
if '--check' in sys.argv:
    sys.exit(0)
def run(*args):
    subprocess.run(args,check=True)
commit = '0a7d702ba75db81ba09de7600adeefcd637588c1'
if not Path('OAI').exists():
    if not Path('.upstream').exists():
        run('git','clone','--filter=blob:none','--no-checkout','https://github.com/openai/math.git','.upstream')
    run('git','-C','.upstream','sparse-checkout','set','lean/OAI')
    run('git','-C','.upstream','checkout','--detach',commit)
    Path('OAI').symlink_to('.upstream/lean/OAI',target_is_directory=True)
assert subprocess.check_output(['git','-C','OAI','rev-parse','HEAD'],text=True).strip() == commit
run('lake','exe','cache','get')
run('lake','build',*json.loads(Path('oai-targets.json').read_text()))
env = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
out = Path('build').resolve()
os.environ['LEAN_PATH'] = str(out)+os.pathsep+env
def build(k):
    obj = out/path(k).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    opts = ['-DautoImplicit=false','-DmaxHeartbeats=800000'] if k in geometry else (
        ['-DmaxHeartbeats=1500000'] if k.startswith('Q472Short.') else [])
    run('lean','-j2',*opts,'-o',str(obj),str(path(k)))
def replay(k):
    with TemporaryDirectory(dir='.') as tmp:
        p = Path(tmp)/'Check.lean'
        p.write_text('import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n  IO.println "replaying '+k+'"\n  replayFromImports '+chr(96)+k+'\n')
        run('lean','-j1',str(p))
workers = int(os.environ.get('JOBS','3'))
with ThreadPoolExecutor(workers) as pool:
    sorter = graphlib.TopologicalSorter(graph)
    sorter.prepare()
    while sorter.is_active():
        ready = sorter.get_ready()
        list(pool.map(build,ready))
        sorter.done(*ready)
    run('lean','Audit.lean')
    if '--replay' in sys.argv:
        list(pool.map(replay,order))
