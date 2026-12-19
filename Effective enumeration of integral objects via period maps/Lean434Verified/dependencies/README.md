# Prepare the pinned OAI Lean dependencies

`prepare.py` checks or builds **2,057 OAI modules** using an existing source
checkout and an already compiled mathlib. The default is **check only**. The
script does not run `lake build`, fetch packages, change a checkout, or use an
existing OAI object directory. It is not a build of the entire upstream library.

## Public inputs

| Input | Public revision | What was checked |
| --- | --- | --- |
| [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) | `0a7d702ba75db81ba09de7600adeefcd637588c1` | OAI package 0.1.0; `lean/OAI` Git tree `544a724ef26a588fb94664d82be9171941f72e35` |
| [mathlib4](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Pinned by the OAI manifest; clean checkout, tree `efa132418a56d0e38c56cc412a06df22178dac5c` |
| [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) | `5045d0056413266e57c625dcd7c365b10e377c52` | `leanprover/lean4:v4.34.1` in both `lean-toolchain` files |
| Lake | Bundled with that Lean release | `5.0.0-src+5045d00` (not a separate package pin) |

The eight Git dependencies of mathlib are pinned identically in both Lake
manifests. Their repository names, commits and tree IDs are in
[upstream.log](audit/upstream.log); the corresponding local revisions and
file checks are in [source-check.log](audit/source-check.log). The Linux x86-64
Lean archive SHA-256 was `47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4`.
The installed Lean and Lake binaries and their two shared libraries matched the
archive. The script checks the Lean commit and Lake version, not binary hashes
for other platforms.

**Source recovery:** no patch to the selected OAI sources is needed. The
original input was a sparse archive, not a Git checkout. Its PAX comment names
the public commit above. Under `lean/` it contained the entire `OAI/` subtree,
`lean-toolchain`, `lake-manifest.json` and `LICENSE`, but not `lakefile.lean`.
Reconstructing the Git tree from the archive and independently from the
extracted files gave the public subtree ID above for all 210,925 files
([full-tree.log](audit/full-tree.log)). The three other files matched their
public Git blobs. The upstream [Lake configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean)
was checked separately. The **contents** can be recovered from Git; the
original archive's compression, headers and byte-for-byte packaging are not
required or guaranteed. No upstream source files or binaries are bundled here.
See the upstream [license](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/LICENSE).

## Requirements and layout

- Python 3.9+ (standard library), Git, and the installed Lean toolchain above
  with `lean` and `lake` in the same `bin/` directory. Tested on Linux x86-64.
  For an offline run, use the installed binary directly, not a toolchain
  manager shim that might try to install a missing toolchain.
- `--checkout`: the `openai/math` root **or** its `lean/` subdirectory at the
  pinned commit. A source-only snapshot also works if it has both pinned
  metadata files and all paths in `sources.sha256` relative to `lean/`.
  Git HEAD is checked when available. The OAI lakefile is checked if present.
- `--mathlib`: a prepared, clean mathlib4 Git checkout, with compiled libraries
  in `.lake/build/lib/lean` and its eight pinned Git checkouts under
  `.lake/packages/<name>`. Each package needs `.lake/build/lib/lean` except
  `Cli`, whose compiled library is not required. A nested mathlib checkout
  with its dependencies installed only as siblings does not fit this layout.
  Do not put OAI artifacts in these libraries. Their existing mathlib and
  package objects are trusted inputs, not rebuilt or authenticated from source.
- `--build-dir`: a new or empty directory **outside both input trees**. Use
  different directories for the smoke test and the full build. Keep all input
  files unchanged while the script runs.

## Run

Run from this directory. Set the four variables to your own paths. The example
uses sibling directories. The optional `sha256sum` checks use GNU coreutils.

```sh
OAI="$PWD/../math"
MATHLIB="$PWD/../mathlib4"
LEAN_BIN="$PWD/../lean-4.34.1-linux/bin/lean"
OUT="$PWD/../oai-output"

sha256sum -c SHA256SUMS
python3 prepare.py --checkout "$OAI" --mathlib "$MATHLIB" --lean "$LEAN_BIN" --check
```

For an independent check on a Git checkout, expect the OAI commit and subtree
IDs in the table, followed by 2,057 successful file checks:

```sh
git -C "$OAI" rev-parse HEAD HEAD:lean/OAI
LIST="$PWD/sources.sha256"
(cd "$OAI/lean" && sha256sum -c "$LIST")
```

Optional two-file test (compiles `OAI.NumberTheory.Transcendence.Basic`, then
`OAI.NumberTheory.Transcendence.Eff.Coefficients`):

```sh
python3 prepare.py --checkout "$OAI" --mathlib "$MATHLIB" --lean "$LEAN_BIN" \
  --smoke --build-dir "$OUT-smoke"
```

**Full selected build, only when explicitly requested:**

```sh
python3 prepare.py --checkout "$OAI" --mathlib "$MATHLIB" --lean "$LEAN_BIN" \
  --modules modules.txt --hashes sources.sha256 --build-dir "$OUT" --jobs 1 --build
LC_ALL=C sort "$OUT/built.txt" | cmp - modules.txt
```

`built.txt` records successful modules in completion order. On failure, check
the first Lean error and start again with a fresh directory; there is no cache
reuse or automatic retry. Keep **all** generated sidecars with the `.olean`
files. In a downstream environment already configured for the same mathlib and
its packages, prepend the complete output library, not the smoke directory:

```sh
export LEAN_PATH="$OUT/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
```

Use `--jobs 1` initially. Each worker launches Lean with `-j1 -s65536`.
A previous compile of `OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog`
alone reached about 38.2 GiB peak RSS and took 1,341 seconds. This is one
observation, not a resource bound or a prediction for another system.

## What is pinned and what was tested

- [modules.txt](modules.txt) is the sorted, duplicate-free inventory, one
  dotted name per line. [sources.sha256](sources.sha256) lists SHA-256, two
  spaces, and the corresponding `OAI/...lean` path in the same order. Both
  files are ASCII with LF endings. The script pins both list digests; the
  options select alternate **locations**, not alternate contents.
- The list reflects the OAI libraries used together, not all upstream files or
  a claim of minimality for a single theorem. It excludes the umbrella
  `OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields` and any
  separate downstream theorem extraction. Historical records cover 1,905
  recursive input signatures and 152 further source/object pairs
  ([record-check.log](audit/record-check.log)).
- Every mode hashes all selected sources and uses `lean --deps-json --stdin`
  to parse imports. The graph is acyclic and closed under OAI imports:
  4,828 internal edges and 920 distinct direct external imports (907 Mathlib,
  12 Lean, 1 Init). Preflight checks for these external `.olean` files; it
  does not elaborate the selected sources. See [selection.log](audit/selection.log)
  and [checked.log](audit/checked.log).
- The build replaces the inherited Lean search path with the new output and
  the pinned mathlib/package libraries, plus Lean's built-in library. A module
  is scheduled only after its selected dependencies succeed. The script uses
  `-DautoImplicit=false` uniformly, as in the upstream lakefile. The historical
  1,905-module batch specified this flag; the 152 supplements did not specify
  it on the command line, and the last 100 used `-DwarningAsError=true`.
  This script does not set that warning flag or override async or heartbeats.
- **Validation scope:** [the two-module test](audit/tested.log) produced ten
  [byte-matching artifacts](audit/smoke-files.log). The scheduler also visited
  all 2,057 nodes with one and three workers **without compiling them**, and
  negative tests rejected altered input and unsafe output paths
  ([extra-tests.log](audit/extra-tests.log)). **No full rebuild was run for
  this package.** These checks do not establish identical full-build outputs
  or verify any downstream theorem.
