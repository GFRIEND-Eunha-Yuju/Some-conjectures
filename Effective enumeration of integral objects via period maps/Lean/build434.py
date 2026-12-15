import os, pathlib, re, hashlib, subprocess, concurrent.futures
from pathlib import Path
root=Path('/mnt/q248')
os.environ['PATH']=str(root/'q478-20261214/external/lean-4.34.1-linux/bin')+':'+os.environ['PATH']
os.environ['LEAN_PATH']='.:/mnt/q248/q478-20261214/external/mathlib4/.lake/build/lib/lean:'+':'.join(map(str,(root/'q478-20261214/external/mathlib4/.lake/packages').glob('*/.lake/build/lib/lean')))
files={p.stem:p for p in Path('Q478').glob('*.lean')}
deps={k:set(re.findall(r'(?m)^(?:public )?import Q478\.(\w+)',p.read_text())) for k,p in files.items()}
ok={}
def build(k):
 p=files[k]
 log=Path('logs',k+'.txt')
 key=Path('logs',k+'.sha')
 out=p.with_suffix('.olean')
 h=hashlib.sha256(p.read_bytes()+str(sorted(ok[d] for d in deps[k])).encode()).hexdigest()
 if out.exists() and key.exists() and key.read_text()==h: return k,h
 key.unlink(missing_ok=True)
 with log.open('w') as g:
  code=subprocess.call(['timeout','180','nice','-n','10','lean','-j1','-o',str(out),str(p)],stdout=g,stderr=subprocess.STDOUT)
 if code: print('FAIL',k,code,flush=True)
 else: key.write_text(h)
 return k,None if code else h
pending=set(files)
with concurrent.futures.ThreadPoolExecutor(20) as pool:
 while pending:
  ready={k for k in pending if all(ok.get(d) for d in deps[k])}
  if not ready: break
  ok.update(pool.map(build,sorted(ready)))
  pending-=ready
print('PASS',sum(bool(x) for x in ok.values()),'TOTAL',len(files),'WAIT',sorted(pending))
Path('logs/status.txt').write_text('\n'.join(k+' '+('WAIT' if k in pending else 'PASS' if ok[k] else 'FAIL') for k in sorted(files)))
subprocess.run(['tar','czf','logs.tgz','logs'],check=True)

