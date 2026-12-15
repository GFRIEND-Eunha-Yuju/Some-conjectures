import subprocess,concurrent.futures,hashlib
from pathlib import Path
def replay(p):
 name=str(p.with_suffix('')).replace('/','.')
 log=Path('logs',name+'.replay')
 stamp=Path('logs',name+'.ok')
 if p.stem not in passed: return False
 key=Path('logs',p.stem+'.sha').read_text()
 if stamp.exists() and stamp.read_text()==key: return True
 with log.open('w') as f:
  r=subprocess.call(['timeout','240','nice','-n','10','leanchecker','-v',name],stdout=f,stderr=subprocess.STDOUT)
 if r==0 and 'replaying '+name in log.read_text(): stamp.write_text(key)
 else: print(name,r,flush=True); return False
 return True
passed={l.split()[0] for l in Path('logs/status.txt').read_text().splitlines() if l.endswith(' PASS')}
with concurrent.futures.ThreadPoolExecutor(10) as pool:
 results=list(pool.map(replay,sorted(Path('Q478').glob('*.lean'))))
print(sum(results),'of',len(results))
if not all(results):raise SystemExit(1)

