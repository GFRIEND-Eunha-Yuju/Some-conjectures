"""Run under lake env in the pinned OAI checkout on the Google Cloud host."""
import os, re, subprocess, hashlib, json, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import threading
import fcntl
os.chdir(Path(__file__).resolve().parent)
out = Path('build')
out.mkdir(exist_ok=True)
lock = open(out / 'compile.lock','w')
fcntl.flock(lock, fcntl.LOCK_EX)
os.environ['LEAN_PATH'] = str(out.resolve()) + ':' + os.environ['LEAN_PATH']
if '4.34.1' not in subprocess.check_output(['lean','--version'], text=True):
    raise RuntimeError('wrong toolchain')
manifest = os.environ.get('Q474_MANIFEST')
files = (map(Path,Path(manifest).read_text().splitlines()) if manifest else Path('Q474').rglob('*.lean'))
source = {'.'.join(p.with_suffix('').parts): p for p in files}
checkout=Path('../check')
upstream={m for p in source.values() for m in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(OAI[.\w]*)',p.read_text())}
missing=[m for m in sorted(upstream)
         if (checkout/Path(*m.split('.')).with_suffix('.lean')).is_file()
         and not (checkout/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean')).is_file()]
if missing:
    print('upstream',missing,flush=True)
    with (out/'upstream.log').open('w') as log:
        rc=subprocess.run(['lake','build',*missing],cwd=checkout,
            env={**os.environ,'LEAN_NUM_THREADS':'6'},stdout=log,stderr=subprocess.STDOUT).returncode
        if rc: print('upstream-error',rc,flush=True)
deps = {n:set(re.findall(r'(?m)^\s*(?:public\s+)?import\s+(Q474[.\w]*)',p.read_text())) for n,p in source.items()}
digests={}
failed=set()
printer=threading.Lock()
def build(n):
    p=source[n]
    dest=(out/p).with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    stamp=dest.with_suffix('.sha256')
    failed_stamp=dest.with_suffix('.error.sha256')
    log=dest.with_suffix('.log')
    digest=hashlib.sha256(p.read_bytes()+b'4.34.1-r1'+''.join(digests[d] for d in sorted(deps[n])).encode()).hexdigest()
    if dest.exists() and stamp.exists() and stamp.read_text()==digest:
        with printer:
            print('cached', n,flush=True)
        return n,digest
    if failed_stamp.exists() and log.exists() and failed_stamp.read_text()==digest:
        with printer:
            print('cached-error',n,flush=True)
        return n,None
    failed_stamp.unlink(missing_ok=True)
    stamp.unlink(missing_ok=True)
    t=time.monotonic()
    with log.open('w') as f:
        rc=subprocess.run(['lean','-j2','-o',str(dest),str(p)],stdout=f,stderr=subprocess.STDOUT).returncode
    with printer:
        print('error' if rc else 'pass',n,round(time.monotonic()-t,2),flush=True)
    if rc:
        msg=log.read_text(errors='replace')
        if rc==1 and ': error' in msg and not any(x in msg for x in
                ('object file','does not exist','unknown module','unknown package','I/O error')):
            failed_stamp.write_text(digest)
        return n,None
    stamp.write_text(digest)
    return n,digest
pending=set(source)
capacity=int(os.getenv('Q474_WORKERS','5'))
active=set()
with ThreadPoolExecutor(max_workers=capacity) as pool:
    while pending or active:
        ready=sorted((n for n in pending if deps[n]<=digests.keys()),
                     key=lambda n: (-sum(n in v for v in deps.values()),n))
        for n in ready[:capacity-len(active)]:
            pending.remove(n)
            active.add(pool.submit(build,n))
        if not active: break
        done,active=wait(active,return_when=FIRST_COMPLETED)
        for future in done:
            n,d=future.result()
            if d: digests[n]=d
            else: failed.add(n)
for n in sorted(pending):
    print('skipped',n,sorted(deps[n]-digests.keys()))
(out/'result.json').write_text(json.dumps({'passed':digests,'failed':sorted(failed),'skipped':sorted(pending)},indent=2))
print('counts',len(digests),len(failed),len(pending),flush=True)
sys.exit(int(bool(failed or pending)))
