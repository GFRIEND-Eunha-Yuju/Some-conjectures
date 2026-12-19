# Rebuild, audit and replay

## Dependencies and search path

Use x86-64 Linux, Python 3.10+ (standard library), the official Lean **4.34.1** release and fresh output directories. The build checks `lean --version` exactly, including the commit. Revisions are recorded in [locks/versions.json](locks/versions.json). `paper` is the source Git revision; `paper_pdf_sha256` identifies the paper. `lake_manifest` refers to mathlib. The baseline OAI inventory digest is not the upstream OAI Lake manifest digest. [The dependency notes](dependencies/README.md) describe source provenance, what was checked against upstream, and the limits of those checks.

Prepare the pinned mathlib checkout, its packages and their `.olean` files first. Use the matching Lean and Lake on `PATH` throughout. Example commands from this directory, with absolute paths in the environment variables:

```bash
set -euo pipefail
: "${LEAN_BIN:?absolute path to the 4.34.1 lean executable}"
: "${MATHLIB:?prepared mathlib4 checkout at the locked commit}"
: "${OAI:?openai/math checkout at the locked commit}"
: "${OUT:?new absolute output path for OAI, outside both checkouts}"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
lean --version
python3 -B scripts/headers.py
python3 -B dependencies/prepare.py --checkout "$OAI" --mathlib "$MATHLIB" --lean "$LEAN_BIN" --check
python3 -B dependencies/prepare.py --checkout "$OAI" --mathlib "$MATHLIB" --lean "$LEAN_BIN" \
  --build-dir "$OUT" --jobs 1 --build
LC_ALL=C sort "$OUT/built.txt" | cmp - locks/oai.txt
export LEAN_PATH="$OUT/lib/lean:$MATHLIB/.lake/build/lib/lean"
for pkg in LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
  export LEAN_PATH="$LEAN_PATH:$MATHLIB/.lake/packages/$pkg/.lake/build/lib/lean"
done
```

`--check` is a preflight, not a build. The OAI build selects 2,057 modules. Keep all module sidecars. With matching, already built dependencies, omit the build and set `OUT` to the corresponding output root. Never add this repository's earlier `Lean/` directory, an old project library or an additional OAI tree to `LEAN_PATH`. Some modules require tens of GiB of memory by themselves; start with one job. Keep all inputs unchanged until all checks finish.

## Project commands

```bash
# Elaborate 2,795 project modules into a new .build/lib, then check all 24 entry points.
python3 -B scripts/build.py --jobs 1
# Inspect raw objects; compare the joint import, statements and axiom dependencies.
python3 -B scripts/audit.py
# Replay the project and two named OAI modules together, excluding the imported base.
python3 -B scripts/replay.py
```

The output roots `.build`, `.audit` and `.replay` must not exist beforehand. If a run fails, keep its diagnostics and use a new directory. For custom paths use `build.py --out DIR`, then `audit.py --lib DIR/lib --work AUDIT_DIR` and `replay.py --lib DIR/lib --work REPLAY_DIR`. Individual compiles use `-j1 -s65536 -DwarningAsError=true`. The project entry file is [scripts/Check.lean](scripts/Check.lean), not a Lake target from the historical tree. The dependency preparation script follows the upstream `autoImplicit` setting; the [dependency notes](dependencies/README.md) document differences from earlier batches. Existing mathlib/package objects remain trusted inputs.

## What the recorded run checked

1. **Inputs and builds.** [Source hashes](locks/sources.sha256) cover the project. [Project imports](locks/imports.json) include repeated records, for example ordinary and meta imports of `Init`. `headers.py` compares all 13,261 records in order to Lean's header parser, without elaborating bodies. `locks/modules.txt` is a topological build order. For the frozen extension each accepted [record](evidence/extension.json) binds its source and output to every transitive project dependency within that extension. The closure hash is SHA-256 of sorted UTF-8 `module<TAB>object_hash<LF>` rows. Baseline and external objects were kept fixed. [Reference hashes](evidence/objects.json) identify the 2,795 project objects in the run. They are not a guarantee of binary reproducibility under other environments.
2. **Joint import.** [Inventory60.lean](scripts/Inventory60.lean) reads the object parts and records names, import lists and flags. [Joint60.in](scripts/Joint60.in) is the body of a generated Lean file importing the 2,947 modules in `locks/audit.txt`. It compares the raw declarations with the imported environment, then collects axiom dependencies. `audit.py` checks the archive against a fresh run. A second check used a separate library layout populated by hard links to the verified objects. This was an isolated import, not another full build. The 15 entry modules were also compiled afresh against that layout. The original audit postprocessor read the two safety flags in reverse for generated helpers. The final checker uses the raw field order (`unsafe`, then `partial`), explicitly inventories the helpers and excludes no theorem.
3. **Replay.** [Joint60.lean](scripts/Joint60.lean) imports the 13,320-module external base once and checks that it does not already include the project. It runs `Lean.Kernel.Environment.replay` in one evolving environment. The 2,104 base modules (42,679 rows) run before the 693 entries in `locks/extension.txt`: OAI `MixedLog`, `MixedAssembly`, then the 691 project additions. Names are written in replay order, which need not equal the build order or the audit order. Only the archived run waited for the extension handoff; the reproduction script supplies both manifests at startup. Overlapping entries are not counted as new independent proofs. The kernel does not verify the generated partial runtime helpers or recheck already imported libraries, the compiler, or Lean itself.
4. **Receipts.** [Summary](evidence/summary.json), [module passes](evidence/replay.log), [imports](evidence/imports.tsv), [declarations](evidence/declarations.tsv) and [signatures](evidence/signatures.txt) describe the same revision. Some hashes in the summary identify original, path-bearing or internal run records that are not distributed. `python3 -B scripts/receipts.py` checks the public records and reconstructs the name-stream digest. `python3 -B scripts/replay.py --transcript-only` checks the archived replay alone. Neither command substitutes for the three project commands above. `SHA256SUMS` is a consistency check, not an external signature.

## Four-machine incremental checks

Development used the [Nero-Lean workflow](https://github.com/Nero-17/Nero-Lean) and [ScienceGradient/DistriLake](https://github.com/ScienceGradient/DistriLake/tree/3e58f2f0c2ec7a4b16c3b2b0f0ae7a17a6784123). See [distributed.json](evidence/distributed.json) for per-module assignments, hashes and limitations. These checks were **separate** from the frozen acceptance run.

| Batch | Peer 1 | Peer 2 | Peer 3 | Independent checks |
| --- | ---: | ---: | ---: | --- |
| P60T | 10 | 11 | 9 | Fourth machine compared 308 declaration rows, 223 theorems; 6,902/6,902 tracked build mappings observed |
| P60W | 11 | 12 | 7 | Fourth machine compared 212 rows, 168 theorems; 8,370/8,370 tracked build mappings observed |
| P60X | 7 | 3 | — | All four read 10 objects each; a joint import observed 1,361/1,361 selected mappings |

P60X reused earlier dependencies with known input differences. The two peers agreed on their output files; independently compiled development objects matched on 100 declaration rows, **not** byte-for-byte. The first readback parser rejected universe suffixes and was corrected before the four successful reads. The 70 incremental compiles are not a cold build of the dependency graph and are not evidence in place of the joint replay.
