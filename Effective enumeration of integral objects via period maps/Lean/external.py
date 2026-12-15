from pathlib import Path
import os,re,subprocess,concurrent.futures,sys
base=Path('/mnt/q248/q478-20261214/external')
os.chdir(base/'math/lean')
lib=base/'mathlib4'
out=base/'objects'
out.mkdir(exist_ok=True)
os.environ['PATH']=str(base/'lean-4.34.1-linux/bin')+':'+os.environ['PATH']
os.environ['LEAN_PATH']=':'.join(map(str,[out,lib/'.lake/build/lib/lean',*(lib/'.lake/packages').glob('*/.lake/build/lib/lean')]))
deps={}
def walk(m):
 if m in deps:return
 p=Path(m.replace('.','/')+'.lean')
 deps[m]=set(re.findall(r'^[ \t]*(?:(?:public|private|meta) +)*import +(?:all +)?(OAI[.][\w.]+)',p.read_text(),re.M))
 for i in deps[m]: walk(i)
def build(m):
 p=Path(m.replace('.','/')+'.lean')
 o=out/p.with_suffix('.olean')
 o.parent.mkdir(parents=True,exist_ok=True)
 if o.exists() and o.with_suffix('.ok').exists():return True
 with o.with_suffix('.log').open('w') as log:
  code=subprocess.call(['timeout','900','nice','-n','12','lean','-j1','-DautoImplicit=false','-o',str(o),str(p)],stdout=log,stderr=subprocess.STDOUT)
 if not code:o.with_suffix('.ok').touch()
 else: print('FAIL',m,code,flush=True)
 return code==0
for target in sys.argv[1:]:
 walk(target)
 print(target,len(deps),flush=True)
if os.environ.get('COUNT_ONLY'):sys.exit()
pending=set(deps)
done=set()
running={}
with concurrent.futures.ThreadPoolExecutor(14) as pool:
 while pending or running:
  ready=[k for k in pending if deps[k]<=done]
  for k in ready:
   running[pool.submit(build,k)]=k
   pending.remove(k)
  if not running:break
  for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
   k=running.pop(f)
   if f.result():done.add(k)
  if len(done)%25==0:print('verified',len(done),'remaining',len(pending),flush=True)
print('verified',len(done),'total',len(deps),flush=True)
sys.exit(int(len(done)!=len(deps)))

