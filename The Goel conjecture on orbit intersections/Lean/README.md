# The Goel conjecture on orbit intersections

Ziyu Neroli  
Our Proof & Imperial College London, United Kingdom

[Paper](../paper.pdf) · [Main theorems](Q472Mordell/Complete.lean) · [Axiom report](evidence/release-audit.log) · [Kernel replay](evidence/replay.json)

For [Goel, Conjecture 6.3](https://hexagonmath.org/pdf/2612.00876v2#page=32), `Q472Short.Complete.decideIntersection_iff` proves that the decision procedure returns true exactly when the forward orbits meet. Both indices start at zero. The two morphisms may be noncommuting and noninvertible. The theorem witness_spec verifies the two indices returned on success and disjointness for every pair of indices on failure.

The input specification [ProjectiveData.Valid](Q472Short/ProjectiveData.lean) requires a valid finite presentation over a number field. It supplies the meaning of the projective equations, origin, subtraction and morphism charts. The algorithm does not ask for generators of the group of rational points or a search bound. [The matrix algorithm](Q472Search/Total.lean) includes mixed Jordan blocks. [The scalar counterexample](Q472/Sharpness/Unbounded.lean) concerns the additional assertion interpreted as a uniform bound on the projective height of the terms of nondegenerate solutions. See [the height computation](Q472Short/ExactHeight.lean).

## Reproduction

Use Linux, Git, elan, Python 3.11 or later and a case-sensitive filesystem. Run these commands from this directory in a fresh checkout.

    python3 verify.py --check
    JOBS=3 python3 verify.py --replay

The first command checks sources, recorded return codes and the dependency graph offline. The second fetches [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), obtains the Mathlib cache, builds the 20 imported OAI targets and their dependencies, compiles the local sources, runs Audit.lean and replays each local module with LeanChecker. Omit --replay for compilation and the axiom report alone. This is a large build. The toolchain is Lean 4.34.1. The Lake manifest pins Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and its dependencies.

The [geometric sources](actualsources.tgz) contain 5008 modules required by the Mordell–Weil theorem. They are unpacked by verify.py. See [attribution and changes](NOTICE.md) and inventory.json. The recorded build used incremental compilation and per-module replay. The evidence covers 5381 distinct modules including the final entry point, counting 57 shared modules once. The [geometric manifest](evidence/verifiedmanifest.json) records source, transitive and compiled object digests and direct dependencies. The [build log](evidence/joinfinal.log) and [entry replay](evidence/complete-replay.json) record the final integration. Audit.lean checks the main declarations together. Their axioms are propext, Classical.choice and Quot.sound.
