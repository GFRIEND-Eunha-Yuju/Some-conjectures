from pathlib import Path
import subprocess,os,concurrent.futures
names = sorted({l.split()[3] for l in Path('logs/summary.txt').read_text().splitlines() if l.split()[2]=='OK' and l.split()[3]!='Q473'})
assert len(names)==521
def run(name):
    p=subprocess.run(['leanchecker','-v',name],capture_output=True,text=True,timeout=130)
    return name, p.returncode, p.stdout.strip(),p.stderr.strip()
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
    result=list(pool.map(run,names))
for m,r,o,e in result:
    print('RESULT',m,r,o,e)
assert all(r==0 and ('replaying '+m) in o for m,r,o,e in result)
print('PASS',len(names))
