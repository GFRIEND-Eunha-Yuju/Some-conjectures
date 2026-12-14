from pathlib import Path
import subprocess, os
lines=Path('logs/summary.txt').read_text().splitlines()
assert " END " in lines[-1], lines[-1]
names=sorted(x.split()[3] for x in lines if x.split()[2] in ('OK','CACHED') and x.split()[3]!='Q473')
assert names
body="""import Mathlib
""" + ''.join("import "+m+"\n" for m in names)+"""
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut total := 0
  for (name, ci) in env.constants do
    if (`Q473).isPrefixOf name && (match ci with | .thmInfo _ => true | _ => false) && !name.isInternal then
      let axioms ← Lean.collectAxioms name
      IO.println s!"THEOREM {name} {axioms}"
      for ax in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      total := total + 1
  IO.println s!"TOTAL {total}"
  if total == 0 then throwError "no theorems found"
"""
Path('Checked.lean').write_text(body)
os.environ["LEAN_PATH"]=str(Path('.lake/build/lib/lean').resolve())+":"+os.environ['LEAN_PATH']
with open("logs/axioms.log","w") as log:
    rc=subprocess.run(["lean","-j","1","Checked.lean"],stdout=log,stderr=subprocess.STDOUT).returncode
    print("EXIT",rc,file=log)
print(len(names), 'modules', 'exit',rc)
raise SystemExit(rc)

