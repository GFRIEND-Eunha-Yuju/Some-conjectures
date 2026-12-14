"""Audit the modules in the last successful part of a build, with scope manifest."""
from pathlib import Path
import sys, os, subprocess, json, hashlib, re, fcntl
os.chdir(Path(__file__).resolve().parent)
os.environ['LEAN_NUM_THREADS']='2'
out = Path('build')
lock = open(out/'compile.lock','w')
fcntl.flock(lock, fcntl.LOCK_EX)
status = json.loads((out/'result.json').read_text())
mods = sorted(status['passed'])
if not mods:
    raise RuntimeError('no successful modules')
dest = Path('audit')/sys.argv[1]
dest.mkdir(parents=True,exist_ok=False)
os.environ['LEAN_PATH'] = str(dest.resolve())+':'+os.environ['LEAN_PATH']
for mod in mods:
    p=Path(*mod.split('.')).with_suffix('.olean')
    (dest/p).parent.mkdir(parents=True,exist_ok=True)
    (dest/p).write_bytes((out/p).read_bytes())
    # Keep a hash with the scoped replay results.
    with (dest/'modules.sha256').open('a') as f:
        print(hashlib.sha256((dest/p).read_bytes()).hexdigest(),p,file=f)
script=''.join('import '+m+'\n' for m in mods)+'''
open Lean
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (name, info) in env.constants do
    if !(§Q474.isPrefixOf name) then continue
    if let .axiomInfo _ := info then throwError "extra axiom {name}"
    if let .thmInfo _ := info then
      let axioms ← Lean.collectAxioms name
      for a in axioms do
        unless [§propext, §Classical.choice, §Quot.sound].contains a do
          throwError "disallowed axiom {a} in {name}"
      IO.println s!"checked {name} {axioms}"
      n := n+1
  if n == 0 then throwError "empty audit"
  IO.println s!"checked theorem count {n}"
'''.replace('§',chr(96)).replace('§Q474.isPrefixOf'.replace('§',chr(96)),'Name.isPrefixOf '+chr(96)+'Q474')
(dest/'Check.lean').write_text(script)
(dest/'scope.json').write_text(json.dumps(status,indent=2))
fcntl.flock(lock, fcntl.LOCK_UN)
def test(task,command):
    with (dest/(task+'.log')).open('w') as f:
        code=subprocess.run(command,cwd=dest,stdout=f,stderr=subprocess.STDOUT).returncode
    print(task,code,flush=True)
    (dest/(task+'.exit')).write_text(str(code)+'\n')
    return code
rc=test('axioms',['lean','-j2','Check.lean'])
def replay():
    # A single leanchecker invocation starts one task per target. Never launch
    # an unbounded prefix replay on a shared machine.
    assert all(not b.startswith(a+'.') for a in mods for b in mods)
    def hashes(folder):
        return dict((path[:-6].replace('/','.'),digest)
                    for digest,path in (s.split() for s in (folder/'modules.sha256').read_text().splitlines()))
    here=hashes(dest)
    todo=set(mods)
    with (dest/'reused.log').open('w') as used:
        for previous in sorted(dest.parent.glob('v[0-9]*'),reverse=True):
            if previous==dest or not (previous/'replay.exit').exists():
                continue
            if any((previous/(n+'.exit')).read_text().strip()!='0' for n in ['axioms','replay']):
                continue
            old=hashes(previous)
            prev=json.loads((previous/'scope.json').read_text())['passed']
            replayed={s.split()[1] for s in (previous/'replay.log').read_text().splitlines()
                      if s.startswith('replaying ')}
            for m in sorted(todo & replayed):
                if prev[m]==status['passed'][m] and here[m]==old[m]:
                    print(previous.name,m,here[m],file=used)
                    todo.remove(m)
    todo=sorted(todo)
    print('direct replay',len(todo),'reused',len(mods)-len(todo),flush=True)
    with (dest/'replay.log').open('w') as f:
        for start in range(0,len(todo),6):
            batch=todo[start:start+6]
            rc=subprocess.run(['leanchecker','-v',*batch],cwd=dest,
                              stdout=f,stderr=subprocess.STDOUT).returncode
            print('replay',start+len(batch),len(todo),rc,flush=True)
            if rc:
                return rc
    names=[s.split()[1] for s in (dest/'replay.log').read_text().splitlines()
           if s.startswith('replaying ')]
    return int(sorted(names)!=todo)
kr=replay()
(dest/'replay.exit').write_text(str(kr)+'\n')
print('scope',len(mods),'compiled,',len(status['failed']),'errors,',len(status['skipped']),'unbuilt')
sys.exit(int(bool(rc or kr)))
