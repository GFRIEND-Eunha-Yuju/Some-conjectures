# The Goel conjecture on sparse powers and quotients

[Paper](../paper.pdf) · [Main theorem](Q474/Counter/Goel.lean#L65) · [Specification](Q474/Arithmetic/OriginalAnswers.lean#L28-L36) · [Counterexample](Q474/Counter/Counterexample.lean#L33-L47) · [Axiom report](evidence/v26/axioms.log) · [Replay](evidence/v26/replay.log) · [Reuse records](evidence/v26/reused.log)

[Goel's Question 6.1(1)](https://hexagonmath.org/pdf/2612.01119v1#page=25) asks for effectivity without a strictly dominant root. The declaration `Q474.Counter.goel_original_answers` proves `Q474.Arithmetic.StackField.OriginalAnswers`. Each of its three clauses gives a single partial recursive function that halts on every valid encoding and satisfies its specification for every interpretation of that encoding. The algorithms use a presentation of a number field and lists of recurrence terms. Indices start at zero.

1. For a simple recurrence and a fixed positive exponent, [PisotSpec](Q474/Arithmetic/PisotAnswer.lean#L35-L45) describes all power hits in the field by a finite list and arithmetic progressions. It includes a cutoff and a root recurrence on each progression. [The finite test](Q474/Arithmetic/OriginalAnswers.lean#L10) decides whether every term is a power.
2. For a general denominator, [MultiplierReportSpec](Q474/Arithmetic/MultiplierReport.lean#L19-L38) identifies the progressions admitting a multiplier identity and lists all hits outside them. After equal roots on each progression are merged, [the output](Q474/Decision/MergedOutputs.lean#L46-L51) gives a quotient witness for each surviving denominator coefficient on the identity progressions.
3. For a [simple denominator](Q474/Arithmetic/CodedResidue.lean#L10-L15), an eventually periodic code decides every [quotient hit](Q474/Decision/QuotientReport.lean#L25-L26), including the finite initial segment. The denominator must be nonzero. The quotient must be integral outside the permitted finite set of places, encoded by the [support of a nonzero algebraic integer](Q474/Decision/SIntegerCriterion.lean).

The separate theorem `Q474.Counter.multiplier_counterexample` shows why the original unmerged denominator coefficients can fail. Over the rationals take `F(n) = 1` and `G(n) = 1 + (n − 1)(−1)ⁿ`, with 2 the only allowed denominator prime. On the progression `n = 2m` the multiplier `m` works, whereas no power of either original coefficient gives the required identity even on a tail.

The formal result concerns recursive computability. Its [period](Q474/Decision/TorsionStep.lean#L12) is computed from the field degree and the exponent. The upstream effective Vojta solver is part of the imported Lean development. See [the interface](Q474/Upstream.lean) and [the fixed source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean#L368-L398).

## Variable exponents

The separate [variable-exponent theorem](Q474/Arithmetic/VariableMain.lean), `Q474.Arithmetic.StackField.variable_recurrence_algorithm`, goes beyond Goel's question. Let a nonzero integer sequence satisfy a homogeneous recurrence given by an irreducible rational polynomial of degree at least two. The ratio of any two distinct complex roots must have infinite multiplicative order. Given the coefficients in ascending order and as many initial terms as the degree, a single partial recursive function halts on every valid input. It returns a bound and the exact finite list of indices at which the term equals an integer raised to some exponent at least two. Every term from the bound onward has a rational prime factor of multiplicity one.

## Offline verification

Run the following command from this directory with Python 3.10 or later. The checker uses only the standard library, makes no network requests and invokes no Lean process.

```sh
python3 verify.py --check
```

The checker validates [SHA256SUMS](SHA256SUMS), recomputes the 731 source and local dependency keys, compares the [build receipt](evidence/a234/result.json) with the [audit scope](evidence/v26/scope.json), checks the exact import list, and parses every axiom report and replay record from v6 through v26. For each reused module it checks the source, local dependency key and recorded compiled object hash of every local dependency against the originating direct replay. This yields 78,969 comparisons, counting the modules themselves. The release contains the [object hash list](evidence/v26/modules.sha256). Recomputing object hashes from binaries and checking proofs in the kernel require a build.

The recorded build a226 finished with 721 passed, zero failed and zero skipped. [Its log](evidence/a226/test-a226.log) shows 719 cache hits and two new compilations. In v25 the two exit codes were zero. There were 14 direct kernel replays, including `Q474.Counter.Goel`, and 707 reuses of earlier direct replays. Earlier snapshots can contain failed or skipped modules. Only successful modules with matching evidence contribute to v25. [Check.lean](evidence/v25/Check.lean) examined 3,295 theorem declarations in the Q474 namespace, including generated lemmas. The main theorem and the counterexample each use only `propext`, `Classical.choice` and `Quot.sound`.

[Build a234](evidence/a234/test-a234.log) passed all 731 modules, with 730 cache hits and one new compilation. [Audit v26](evidence/v26/Check.lean) checked 3,344 theorem declarations in the Q474 namespace, including generated lemmas. It replayed the ten additional modules directly and reused the 721 previous results. Both audit exit codes were zero. The variable-exponent theorem uses the same three axioms. The four additional OpenAI modules have separate [build](evidence/variable-deps.log) and [replay](evidence/variable-replay.log) records.

## Fresh build and full kernel replay

Use Linux, a case-sensitive filesystem, Git, elan, Python 3.10 or later and a UTF-8 locale. The toolchain is Lean 4.34.1. [The Lake configuration](upstream/lakefile.lean) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The following commands create a fresh working copy with `check` and `manuscript` as sibling directories. Run them in a Bash shell from this directory. The build is substantial.

```bash
set -euo pipefail
python3 verify.py --check
release="$PWD"
base="$(mktemp -d)"
mkdir "$base/check" "$base/manuscript"
cp -R "$release/Q474" "$base/manuscript/"
cp "$release"/{build.py,check.py,lean-toolchain} "$base/manuscript/"
cp "$release"/upstream/{lakefile.lean,lake-manifest.json} "$base/check/"
cp "$release/lean-toolchain" "$base/check/"
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
git init -q "$base/math"
git -C "$base/math" remote add origin https://github.com/openai/math.git
git -C "$base/math" sparse-checkout set lean
git -C "$base/math" fetch --filter=blob:none --depth=1 origin "$rev"
git -C "$base/math" checkout -q --detach "$rev"
test "$(git -C "$base/math" rev-parse HEAD)" = "$rev"
cd "$base/check"
ln -s "$base/math/lean/OAI" OAI
ln -s "$base/math/lean/ComparatorChallenges" ComparatorChallenges
elan toolchain install leanprover/lean4:v4.34.1
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lake build OAI.NumberTheory.EffectiveVojta.SolverTheorems OAI.NumberTheory.Transcendence.Eff.QE
LEAN_NUM_THREADS=2 lake env leanchecker -v $(awk '{print $2}' "$release/evidence/variable-replay.log")
unset Q474_MANIFEST
export Q474_WORKERS=3
lake env python3 -u "$base/manuscript/build.py"
lake env python3 -u "$base/manuscript/check.py" fresh
cd "$base/manuscript/audit/fresh"
test "$(cat axioms.exit)" = 0
test "$(cat replay.exit)" = 0
test "$(grep -c '^replaying Q474\.' replay.log)" = 731
test ! -s reused.log
cmp Check.lean "$release/evidence/v26/Check.lean"
grep '^checked theorem count ' axioms.log
printf 'Fresh audit in %s\n' "$PWD"
```

`build.py` builds any missing imported OAI targets before the local modules. `Q474_WORKERS` sets the number of concurrent local compilation jobs. `check.py` copies the successful local objects into a new audit directory, checks the axiom whitelist and runs LeanChecker in batches. The fresh workspace has no prior audit cache, so all 731 local modules are replayed directly. The final checker import list should match the recorded list. The ordering of compiled modules in JSON and of declarations in the axiom log may vary.

## Credits

Ziyu Neroli, Our Proof & Imperial College London, United Kingdom. The build uses [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [Lean](https://github.com/leanprover/lean4/tree/v4.34.1).
