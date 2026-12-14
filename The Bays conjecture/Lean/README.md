# The Bays conjecture

Ziyu Neroli  
Our Proof & Imperial College London, United Kingdom

[Paper](../paper.pdf) · [Theorem 4.1](Q475/Unconditional.lean) · [Axiom report](evidence/build/Q475.Unconditional.log) · [Kernel replay](evidence/replay/Q475.Unconditional.txt)

The entry point is `Q475.perfect_dagger_unconditional`. It proves [Bays, Corollary 1.2, assertion (†)](https://arxiv.org/pdf/2610.27963v1#page=3) for the complex multiplicative group in each positive dimension. The proof uses no additional axioms. Its dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proof

Projection to the additive coordinates identifies the graph with the additive group of complex tuples. Consequently an arbitrary finitely generated subgroup of the graph is represented by an additive subgroup Λ with proof `Λ.FG`. The last hypothesis requires algebraicity of every coordinate exponential for every member. The conclusion negates Zariski density, expressed by testing nonzero regular functions.

| Paper | Lean sources |
| --- | --- |
| Graph, density and perfect rotundity | [Variety](Q475/Variety.lean), [RotundBase](Q475/RotundBase.lean), [SEACBase](Q475/SEACBase.lean) |
| Exponent differences | [SupportProof](Q475/SupportProof.lean), [NumberSupport](Q475/NumberSupport.lean), [EvertseRatio](Q475/EvertseRatio.lean), [LaurentHeight](Q475/LaurentHeight.lean) |
| Algebraic coefficients | [AlgebraicProjection](Q475/AlgebraicProjection.lean) |
| Periods and multiplicative independence | [Baker bridge](Q475Baker.lean), [AlgebraicBridge](Q475/AlgebraicBridge.lean), [AlgebraicDagger](Q475/AlgebraicDagger.lean) |
| Support and rank descent | [Descent](Q475/Descent.lean), [AlgebraicRows](Q475/AlgebraicRows.lean), [Unconditional](Q475/Unconditional.lean) |

Lean implements a generic point by an ultrafilter on the intersection. Conjugation fixing the algebraic numbers separates the logarithms in the lifted equations. The paper gives the equivalent geometric argument with algebraic points in a fibre. The proof of the exponent bound is `algebraicSupport_proved`. The older Laurent hypotheses found in shared imports are absent from the entry point.

## Reproduction

Use Lean 4.36.0, Python 3.10 or later and [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at the revision in lakefile.toml. From this directory run

```sh
python3 verify.py
lake update
lake exe cache get
ulimit -s 131072
lake env python3 verify.py --rebuild
```

The first command checks archived evidence, including the source hashes. The last command compiles the sources in dependency order in a temporary output directory and runs leanchecker on each module. The published logs come from the original incremental build and individual kernel replays. The portable script reproduces those operations. The [manifest](evidence/manifest.json) records the original source and object hashes. Object hashes may depend on the build environment.

## Sources and acknowledgements

The release contains 101 modules in the import closure of Q475.Unconditional, 26 Baker-related modules including the bridge and audit, and 152 modules from the subspace theorem development.

* Javier Cobos del Álamo and contributors, [Matveev's theorem in Lean 4](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550). The 24 Matveev sources are unchanged. See the [citation](Matveev/CITATION.cff) and [Apache 2.0 licence](Matveev/LICENSE). The logarithm theorem used here is Baker, *Transcendental Number Theory*, Theorem 2.1.
* [Subspace-Theorems](https://github.com/dleen/Subspace-Theorems/tree/28bf29e2947ac05cf0e673a2c30be4cd9026d17e), [Apache 2.0 licence](LICENSE-Subspace-Theorems). The directories ArithmeticHeights, DiophantineApproximation and Evertse1984 contain the required sources. Local compatibility edits in DiophantineApproximation add explicit types in NormForm, add explicit types and a noncomputable annotation in PlaceProd, and remove two redundant extensionality steps and specify a membership type in DecomposableForm. The theorem statements are unchanged. See [Evertse's paper](https://www.numdam.org/item/CM_1984__53_2_225_0/).
