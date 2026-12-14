# Uniform torsion over solvable extensions

Ziyu Neroli, Our Proof & Imperial College London, United Kingdom

For positive dimension g and degree bound d, the first bound gives a finite set of primes common to all the varieties in the paper over the maximal solvable extension. For each derived length h, the second gives a common bound on the size of the torsion subgroup over the corresponding layer. Both require the absence of geometric CM factors.

[Main theorem](Q473/Main/JacobianClaim.lean) · [Statements over fields](Q473/Variety/FieldStatements.lean) · [Types and axioms](logs/main.log) · [Paper](../paper.pdf)

## Proof and hypotheses

`Q473.Main.solvable_torsion_of_jacobian` proves both bounds with the following eight explicit hypotheses. The first two give weak Bombieri–Lang via [FixedWeakLang](Q473/CountBridge/FixedWeakLang.lean). The third supplies ground-field Coleman finiteness. [Original](Q473/Main/Original.lean) contains the alternative entry point `Q473.Main.solvable_torsion`, which starts with that finiteness statement and uses inputs 4–8.

1. [FixedRelativeJacobian](Q473/HeightBridge/FixedJacobian.lean). [OpenAI, relativeJacobianBound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean), applied to the identity extension of the target number field. The original Lean 4.34.1 proof is external to this development.
2. [SerreHyperplaneHilbert](Q473/CountBridge/SheafHilbert.lean). For an integral projective scheme of positive dimension over a number field, the sections of the twists of a coordinate hyperplane quotient have finite dimension and eventually a Hilbert polynomial of degree at most the dimension minus one. The coordinate is nonzero at the generic point. See the Stacks Project on [coherent cohomology](https://stacks.math.columbia.edu/tag/02O6), [Hilbert polynomials](https://stacks.math.columbia.edu/tag/0BEM) and [Serre vanishing](https://stacks.math.columbia.edu/tag/08AE).
3. [GoelTheorem](Q473/Main/JacobianClaim.lean). [Goel, Theorem 1.2, p. 2](https://hexagonmath.org/pdf/2612.01578v1#page=2), ground-field conclusion. Non-density for smooth geometrically integral projective varieties of general type and positive dimension over every number field implies finiteness of the ring isomorphism classes of ground-field endomorphism rings in fixed dimension and bounded degree. This replaces the paper's separate fourth-power argument.
4. [GeometricUniformisation](Q473/ModelBridge/UniversalTori.lean). [Milne, Abelian Varieties, I, Theorem 2.9](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=20). For each complex embedding, a basis of the period lattice gives a topological group isomorphism with a product of twice the dimension many circles.
5. [GroundSemisimplicity](Q473/Main/OrderTheorem.lean). [Milne, §12](https://www.jmilne.org/math/xnotes/AVs.pdf#page=20). Complete reducibility over the number field gives semisimplicity of its rational endomorphism algebra.
6. [OrderLatticeFiniteness](Q473/Main/OrderTheorem.lean). Reiner, *Maximal Orders*, Theorem 26.4, as cited by [Orr, Skorobogatov and Zarhin](https://arxiv.org/pdf/1809.01440#page=13). Jordan–Zassenhaus for lattices of fixed integral rank over the opposite of a full order in a finite-dimensional semisimple rational algebra.
7. [PoincareDecomposition](Q473/Division/PoincareFactors.lean). Milne, §12, over the algebraic closure. Group the simple factors by isogeny class. The resulting addition map is surjective with finite kernel on geometric points.
8. [FiniteEtaleQuotients](Q473/Division/FiniteQuotientDef.lean). Quotient of an abelian variety over a number field by a finite étale closed subgroup. Free translation gives the [quotient torsor](https://stacks.math.columbia.edu/tag/07S7), a finite étale surjection with the given scheme-theoretic kernel.

## Reproduction

Use Linux, Python 3, Bash and elan with Lean 4.36.0. Mathlib is pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Dependencies are fetched separately under their respective licences. From a fresh copy of this directory run

    sha256sum -c SHA256SUMS
    lake exe cache get
    bash verify.sh

The script uses eight workers and writes fresh logs in place. It resolves package paths through Lake. The archived run used the same pinned libraries from a prebuilt cache. [Build](logs/summary.txt) covers 521 modules and the import-only root. [Axiom audit](logs/axioms.log) covers 1,932 theorems. Both main declarations use propext, Classical.choice and Quot.sound. Their mathematical hypotheses are explicit parameters. [Lean.Replay](logs/kernel.log) reports 4,796 safe constants and names two skipped compiler-generated unsafe recursive implementations. [leanchecker](logs/single.log) replayed all 521 non-root modules. [Dependency trace](logs/trace.log) records project declarations used by each entry point.
