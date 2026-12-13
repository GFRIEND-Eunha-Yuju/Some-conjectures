import threading,builtins
_print_lock=threading.Lock()
def print(*args,**kwargs):
 with _print_lock:
  builtins.print(*args,**kwargs)
from pathlib import Path
import re,sys,shutil,hashlib,subprocess,concurrent.futures,graphlib,os,tarfile
root=Path.cwd()
name=sys.argv[1]
stage=root/('release_'+name)
import tempfile
stage=Path(tempfile.mkdtemp(prefix='clean_',dir=root))
g=graphlib.TopologicalSorter()
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n)
 p=Path(n.replace('.','/')+'.lean')
 if not p.exists():
  assert n.split('.')[0] in 'Mathlib Std Lean Init Batteries Aesop Qq'.split(),n
  return
 source=p.read_text(encoding="utf-8-sig")
 if n=="Architect":source=source.replace("public import Architect.Load\n","")
 deps=re.findall(r'(?m)^\s*(?:public |private |meta )*import ([.\w]+)',source)
 g.add(n,*(d for d in deps if Path(d.replace('.','/')+'.lean').exists()))
 for d in deps:visit(d)
 (stage/p).parent.mkdir(exist_ok=True,parents=True)
 if n=="Architect":(stage/p).write_text(source)
 else:shutil.copyfile(p,stage/p)
visit(name)
os.chdir(stage)
g.prepare()
def check(n):
 p=Path(n.replace('.','/')+'.lean')
 args=['lean','-j3','-DmaxHeartbeats=3200000']
 if n.startswith(('PrimeNumberTheoremAnd.','PrimeGapsTheory.','PrimeGapsCert.')):args+=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
 r=subprocess.run(args+['-o',str(p.with_suffix('.olean')),str(p)],capture_output=True,text=True)
 s=r.stdout+r.stderr
 for line in s.splitlines():
  if 'depends on axioms' in line:
   match=re.search(r'depends on axioms: \[(.*)\]',line)
   if match is None or set(match.group(1).split(', '))-{'propext','Classical.choice','Quot.sound'}: raise RuntimeError('Unexpected axiom list: '+line)
 if r.returncode or 'sorryAx' in s or 'declaration uses '+chr(96)+'sorry' in s:
  print(s[:2400],flush=True);raise RuntimeError(n)
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p,flush=True)
 for line in s.splitlines():
  if 'depends on axioms' in line or 'does not depend on any axioms' in line:print(line,flush=True)
 return n
with concurrent.futures.ThreadPoolExecutor(5) as pool:
 f={}
 while g.is_active():
  for n in g.get_ready():f[pool.submit(check,n)]=n
  for t in concurrent.futures.wait(f,return_when=concurrent.futures.FIRST_COMPLETED).done:
   g.done(t.result());del f[t]
print('BUILT',len(list(stage.rglob('*.lean'))),flush=True)
def replay(n):
 code=f'import LeanChecker\nopen Lean\n#eval do\n  replayFromImports (String.toName "{n}")\n  IO.println "PASS {n}"\n'
 r=subprocess.run(['lean','--stdin'],input=code,capture_output=True,text=True)
 if r.returncode or 'PASS '+n not in r.stdout:raise RuntimeError((n,r.stdout,r.stderr))
 print('PASS',n,flush=True)
with concurrent.futures.ThreadPoolExecutor(5) as pool:
 list(pool.map(replay,['.'.join(p.with_suffix('').parts) for p in Path('.').rglob('*.lean')]))
print('REPLAYED',len(list(stage.rglob('*.lean'))),flush=True)
