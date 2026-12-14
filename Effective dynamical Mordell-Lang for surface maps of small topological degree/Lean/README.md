# Effective dynamical Mordell-Lang for surface maps of small topological degree

[Paper](../paper.pdf) · [Main result](Q476/EffectiveDML.lean) · [Declarations and axioms](evidence/axioms.log) · [Kernel replay](evidence/replay.log)

In the namespace `Q476.Algo.LocalCharts`, `effectiveDML` returns a finite list of pairs. A pair (a,b) represents the times a + bt for nonnegative integers t. The theorem `effectiveDML_correct` proves that this union equals the hitting set for every well-defined trajectory under the hypotheses of Theorem 9.1.

The number field is presented by a monic irreducible polynomial and a power basis. The surface is given by homogeneous generators of its geometrically prime ideal. The degree gap and existence of the orbit are promises. The algorithm constructs the height estimates and the verifier for periodic curves internally.

## Reproduction

Lean 4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are pinned in this directory. Run the following commands here.

```sh
sha256sum -c SHA256SUMS
lake update
lake exe cache get
LEAN_NUM_THREADS=2 lake build Q476
lake env lean -j2 Inspect.lean
lake env lean -j2 --run ReplayQ476.lean evidence/modules.log
LEAN_NUM_THREADS=2 lake env leanchecker -v Q476.EffectiveDML
```

The [verification summary](evidence/review.log) records six individual leanchecker runs, the declaration checks and the full replay against mathlib. The replay covered 562 project modules and 153 NYLL modules with 11507 constants. The main theorem uses only propext, Classical.choice and Quot.sound. See [NYLL sources](NYLL-SOURCE.md), NYLL-LICENSE, NYLL-NOTICE and RABIN-LICENSE for third-party material.
