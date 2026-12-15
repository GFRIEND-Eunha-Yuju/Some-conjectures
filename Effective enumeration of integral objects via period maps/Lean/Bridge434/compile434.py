import hashlib, concurrent.futures, subprocess, re, sys
from pathlib import Path
files={p.stem:p for p in Path('.').glob('*.lean') if p.stem in sys.argv[1:]}
deps={k:set(re.findall(r'^import (\w+)$',p.read_text(),re.M))&set(files) for k,p in files.items()}
done={}
def compile_one(k):
 p=files[k]
 sig=hashlib.sha256(p.read_bytes()+str(sorted(done[d] for d in deps[k])).encode()).hexdigest()
 stamp=p.with_suffix('.hash')
 if stamp.exists() and stamp.read_text()==sig and p.with_suffix('.olean').exists():return sig
 stamp.unlink(missing_ok=True)
 r=subprocess.run(['bash','check.sh',k],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
 if r.returncode:
  print('FAIL',k,r.stdout.decode()[:380],flush=True)
  return ''
 print('PASS',k,flush=True)
 stamp.write_text(sig)
 return sig
with concurrent.futures.ThreadPoolExecutor(9) as pool:
 pending={}
 while True:
  ready=[k for k in files if k not in done and k not in pending.values() and all(done.get(d) for d in deps[k])]
  for k in ready:pending[pool.submit(compile_one,k)]=k
  if not pending:break
  finished,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
  for job in finished:done[pending.pop(job)]=job.result()
print('PASS',sum(bool(v) for v in done.values()),'of',len(files),'blocked',set(files)-set(done),flush=True)
Path('compile-order.txt').write_text(' '.join(k for k in done if done[k]))
