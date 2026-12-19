# Effective enumeration of integral objects via period maps · Lean 4.34.1

[Paper](../paper.pdf) · [Statement guide](FIDELITY.md) · [24 Lean signatures with axiom output](evidence/signatures.txt) · [Validation summary](evidence/summary.json) · [Reproduction](REPRODUCE.md)

This directory is a separate, single-toolchain formalization of the paper dated 14 December 2026. It builds on [Nero-17/Some-conjectures](https://github.com/Nero-17/Some-conjectures/tree/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Effective%20enumeration%20of%20integral%20objects%20via%20period%20maps). It does not replace the earlier `Lean/` tree. Do not mix objects from the two distributions.

## What the results say

The input is **one finite presentation**, including the field, places, atlas and groupoid operations. A single partial recursive program is guaranteed to return the eligible generic isomorphism classes exactly once on promised inputs. Its answers include descent data, not just geometric points. The count is partial recursive too. The program does not need the period map, a resolution or a geometric certificate as additional input. This is a computability theorem on encodings, not a shipped enumerator binary or a decision procedure for the promises.

| Paper | Start here | What to check |
| --- | --- | --- |
| Definitions 1.1–1.2 | [Input](src/PlaceRaw.lean), [lifts](src/PeriodSearch.lean), [answers](src/PlaceBoundary.lean) | Integral model, analytic promise, essential image and representatives |
| Hypothesis 2.1, Proposition 2.2 | [HypothesisCut](src/WholeHypothesisCut.lean), [prescribed constants](src/Prescribed.lean), [arithmetic interface](src/ArithmeticInput.lean) | `hypothesis21_iff_cutsTarget`; separate `checked_hypothesis21` |
| Theorem 3.2 | [WholeTheoremThree](src/WholeTheoremThree.lean), [certificate reduction](src/WholeDetEnumeration.lean) | `theorem_3_2`, `certificate_enumeration_of_cut` |
| Lemma 4.1 | [Normalized groupoid](src/TestWhole43Lemma.lean), [charts](src/TestWhole43Atlas.lean) | `lemma41_of_node43`, `compatible43`, `polarized43` |
| Proposition 4.2, Theorem 5.1 | [ConnectedCurve](src/TestGrowth55Hypothesis.lean) | `proposition_4_2`, `enumeration_from_hypothesis` |
| Example 5.2 | [Classification](src/TwelveJoint.lean), [stack](src/TwelvePeriodStack.lean) | Three parameters and four twists give twelve classes |
| Theorem 6.1 | [One program](src/TestPower60Enumeration.lean), [resolution comparison](src/TestWeak60Equivalence.lean), [general statement](src/TestWeak60Enumeration.lean) | `effective_enumeration`, `weak_iff_seven`, `theorem_6_1_weak` |
| Theorem 7.1 and sharp dimensions | [Examples](src/TestSeven56.lean), [minima](src/TestSeven56Min.lean), [lifting failure](src/TestSeven56Failure.lean) | `theorem_7_1_complete`, `section_seven`, `minima`, `failure_minima` |

In particular, **Hypothesis 2.1 is explicit** in the reduction in Theorems 5.1 and 6.1. The separate instantiation uses the pinned arithmetic development. A report of standard Lean axioms is not a claim that the hypotheses of a theorem have disappeared. Theorem 6.1 permits an arbitrary smooth proper birational resolution over the reduced affine complex atlas. Finiteness of fibres is imposed downstairs, not on the pullback. The last section distinguishes the examples from the lower bounds for inputs with infinitely many eligible classes. See [FIDELITY.md](FIDELITY.md) for the precise scope of each formulation.

## Verification scopes

| Scope | Modules | Declaration rows | Theorem rows | Internal partial helpers |
| --- | ---: | ---: | ---: | ---: |
| Project sources in `src/` | 2,795 | 50,796 | 33,370 | 37 |
| Joint kernel replay, including two late OAI dependencies | 2,797 | 50,861 | 33,408 | 37 |
| Joint declaration and axiom audit, including 150 further OAI modules | 2,947 | 57,100 | 38,020 | 41 |

- The last row contains **57,037 distinct names**, including **37,957 distinct theorem names**. Declaration rows include identical copies. The replay checked overlapping declarations against existing types, values, universe parameters and safety flags. See [overlaps](evidence/overlap.tsv) and [replay transcript](evidence/replay.log).
- **No theorem was excluded.** The [41 named helpers](evidence/helpers.tsv) are compiler-generated internal partial definitions (`isUnsafe = false`, `isPartial = true`); the kernel replay scope contains 37 of them. Their runtime implementations are not kernel proofs. The imported external base is not replayed.
- The [declaration audit](evidence/declarations.tsv) permits only `propext`, `Classical.choice` and `Quot.sound`; no added axiom, proof placeholder or conflicting declaration was accepted. Each of the [24 entry points](locks/anchors.txt) uses exactly this set. The [15 modules defining them](evidence/recompiled.json) were recompiled against isolated dependencies; all 15 `.olean` hashes matched.
- The release uses a checked baseline of 2,104 project modules plus a frozen 691-module extension. This is not a claim of a second cold rebuild of the entire project or of all dependencies from scratch in this directory. The [build and audit notes](REPRODUCE.md) distinguish source, object, import and kernel checks.

## Quick checks without Lean

Run from this directory with Python 3.10+ and GNU coreutils:

```sh
sha256sum -c --quiet SHA256SUMS
python3 -B scripts/build.py --verify-only
python3 -B scripts/receipts.py
```

These check the distribution and archived records. They **do not** invoke the kernel. To rebuild and replay, follow [REPRODUCE.md](REPRODUCE.md).
