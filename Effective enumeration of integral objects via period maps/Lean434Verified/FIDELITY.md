# Effective enumeration of integral objects via period maps

## Scope and Lean declaration guide

The numbering follows the paper dated 14 December 2026. Paths are relative to the source distribution. The guide identifies the mathematical statements and their finite encodings, not a line-by-line translation of the proofs or a build report.

For the **general resolution** reading of Theorem 6.1, start with `Q478.Weak60.theorem_6_1_weak` in `src/TestWeak60Enumeration.lean`. For the **same algorithm** across the main enumeration theorems, start with `Positive.TheoremSix.Descent56.effective_enumeration` in `src/TestPower60Enumeration.lean`. For the examples and dimension bounds together, see `Q478.TheoremSeven.Seven56.section_seven` in `src/TestSeven56.lean`.

## §1 · What the algorithm receives and returns

**Definition 1.1.** The input fixes a number field, a finite set of places and one affine étale groupoid over the ring of S-integers. The equations describe both projections, units, inverse and composition. The two projections are étale and the map from arrows to pairs of objects is finite. Flatness over the arithmetic base is not required.

- `src/CechAtlas.lean`: `Bridge434.Cech.Atlas`. See `Positive.PlaceInput.Presents` in `src/PlaceInput.lean` for the places.
- `src/PlaceRaw.lean`: `Positive.Output.PlaceRaw.Input` and `Positive.Output.PlaceRaw.Represents`. The target projection is encoded through the relative algebra. See `Positive.Output.PlacePresentation.OperationEquations` in `src/PlacePresentation.lean` and `Positive.Whole.AtlasPresentation.finite_input_iff` in `src/WholeAtlasPresentation.lean`.
- `src/StackTransport.lean`: `Positive.Output.StackTransport.Tests` relates the groupoid to the stack it presents. This relation is part of the correctness statement, not another input to the algorithm.

**Definition 1.2.** For some complex embedding, local holomorphic lifts on the reduced complex atlas take values in a common real polarized period domain. They have discrete local fibres, satisfy horizontality on the smooth branches and agree up to a fixed countable group of isometries across arrows. See `Positive.Active.RealLocalLift` in `src/PeriodSearch.lean` and `Positive.Active.PeriodDomainInput.Data.Lifts` in `src/PeriodDomainInput.lean`. This is a promise about the input, not a request for equations for a period map.

**Output.** Eligibility means membership in the essential image of restriction from the ring of S-integers to the generic field. Each eligible generic isomorphism class occurs at exactly one list position. A representative gives an atlas point over a finite Galois extension and descent arrows. Different words can represent the same object; uniqueness is not canonicity of encodings. See `Positive.Output.PlaceCodes.ExactList` in `src/PlaceCodes.lean` and `Positive.Output.PlaceBoundary.Answer` (`once`, `models`, `galois`) in `src/PlaceBoundary.lean`.

`Partrec` asserts partial recursive computability. The guarantees include termination on inputs satisfying the stated promises, not a decision procedure for those promises. The count is computed from the answers. These are existence theorems for programs on finite codes, not a claim that a standalone executable has been run.

## §2 · Hypothesis 2.1 and Proposition 2.2

In `src/WholeHypothesisCut.lean`, the order of quantifiers in `Positive.Whole.HypothesisCut.Hypothesis21` matters:

```lean
abbrev PaperInput := (Coeff × EqProjective) × SectionWord
def Hypothesis21 : Prop := ∃ f, Partrec f ∧ Solves f
```

**One** program works over all number fields. In `Solves`, a valid input describes a smooth, projective, geometrically integral variety of positive dimension, an embedding specifying the hyperplane class H, a positive integer m and a nonzero section of mK − H. `Describes` ties the finite section code to that section. `Exceptional` requires a proper closed subset containing **all points rational over the input field**. `ClosedCode` tests its chart equations over field extensions. This last test describes the subset; it does not require the subset to contain all points of bounded degree.

Two different uses of the arithmetic result should be distinguished:

1. `Positive.Whole.HypothesisCut.hypothesis21_iff_cutsTarget` proves equivalence with the target-cut specification for these encodings. The forward implication `Hypothesis21.cutsTarget` uses the supplied solver. The conditional enumeration proofs can therefore use any witness to Hypothesis 2.1.
2. `Positive.Whole.HypothesisCut.checked_hypothesis21` supplies an instance by the reverse implication, using `Q478.External.equation_cut_hyperplane` in `src/ArithmeticInput.lean`. The prescribed-constant route of Proposition 2.2 is anchored by `Q478.External.prescribed_exclusion` in `src/Prescribed.lean`. This separate derivation does not add a second solver to the conditional statements.

## §§3–5 · From a local lift to enumeration

**Definition 3.1 and Theorem 3.2.** `Positive.Whole.CertificateCondition` (`src/WholeCriterion.lean`) ranges over every positive-dimensional reduced saturated closed node of the generic fibre defined over the ground field. In `Positive.Whole.AtlasCertificate` (`src/WholeAtlasCertificate.lean`), after a finite field extension the modification is projective on the given atlas. The finite étale cover must be surjective over the **whole modification**. Only the dominant map to the general-type target may be restricted to a nonempty saturated open above the isomorphism locus. The certificates need not be supplied. Compare `Positive.Whole.theorem_3_2` in `src/WholeTheoremThree.lean` with `Positive.Whole.certificate_enumeration_of_cut` in `src/WholeDetEnumeration.lean`, which takes the arithmetic procedure explicitly.

**Lemma 4.1.** The statement concerns the full normalized groupoid, not just one component or a dense open.

- `src/TestWhole43Lemma.lean`: `Positive.Whole.NormalModification.lemma41_43` works on a given full normalization. `Positive.Whole.lemma41_of_node43` constructs the normalized groupoid for a reduced saturated closed node in the affine complex fibre. Disconnected, zero-dimensional and empty nodes are allowed.
- `src/TestWhole43Atlas.lean`: `Positive.Whole43.Family` and `Positive.Whole43.Descent` express the real local system by charts covering every point and locally constant transport on arrows, with unit and composition laws. The chart maps pull back the given lift germs.
- `src/TestWhole43Lemma.lean`: `Positive.Whole43.compatible43` and `Positive.Whole43.polarized43` give compatibility, polarization, equivariance and the variation on smooth charts. In `src/PureFrameTate.lean`, `Positive.Active.PureFrameTate.VariationOn.kernel` equates the two differential kernels **at every smooth chart point**. Generic immersivity alone would not give this equality. No single global lift is asserted.

**Proposition 4.2 and Theorem 5.1.** In `src/TestGrowth55Hypothesis.lean`, `Positive.Whole.ConnectedCurve.proposition_4_2` produces a normalized certificate for each positive-dimensional node. `condition_of_local_lift` and `lifts_of_certificates` transfer the guarantee to the original lifting condition. `Positive.Whole.ConnectedCurve.enumeration_from_hypothesis` supplies one enumerator and its count under Hypothesis 2.1. The predicate `fun _ => True` removes an auxiliary filter, not the lifting condition.

**Example 5.2.** Over ℤ[1/2], the three parameters −1, 1/2, 2 pair with the four torsor classes represented by 1, −1, 2, −2. See `Q478.Twelve.TwelveJoint.example_5_2_joint` and `Q478.Twelve.TwelveJoint.twelve_by_generic_period` in `src/TwelveJoint.lean`, and `Q478.Twelve.TwelvePeriodStack.twelve_by_period` in `src/TwelvePeriodStack.lean`. These identify and count the twelve classes; they are not a transcript of running the general search.

## §6 · Theorem 6.1 and the resolution convention

**Where the conditions hold.** The orbit map has finite fibres and respects arrows on the **original** complex atlas. Its pullback admits horizontal local lifts. There is no finite-fibre requirement on the pullback. The singularity test applies to the **reduced** complex atlas. `Positive.TheoremSix.Descent56.isolatedOrKlt` in `src/TestBranch57Program.lean` is a disjunction:

- `Positive.Whole.ConnectedCurve.isolatedLocus` (`src/TestGrowth55Hypothesis.lean`) bounds the dimension of the non-smooth locus by zero. This alternative does not require normality.
- The other alternative requires normality and `Positive.TheoremSix.Descent56.ComponentKlt` (`src/TestBranch57Atlas.lean`). On every connected component, `Positive.TheoremSix.Descent56.ZeroKlt` (`src/TestBranch57Wall.lean`) uses a rational form in the actual top degree, its ℚ-Cartier canonical divisor and zero boundary. On every smooth proper birational model, the divisor of the pulled-back form must give discrepancy strictly greater than −1 at every prime divisor. This is not restricted to quotient singularities.

**Why an arbitrary proper resolution suffices.** The paper says “on a resolution”. The following declarations distinguish the witness one may supply from the model used in the proof.

1. `Q478.Weak60.WeakPeriod` (`src/TestWeak60Period.lean`) allows a smooth complex source Y and a proper map `p` to the reduced atlas X, over ℂ, with `Scheme.BirationalOver p (𝟙 X)`. Birationality concerns this map, not just the two abstract schemes. No projectivity, strict normal crossings boundary, connectedness or irreducibility of Y is postulated.
2. `Positive.Whole.Seven44.SevenPeriod` (`src/TestSeven44.lean`) uses the library's `Resolution.Model` and `Resolution.Model.Resolves`: a smooth quasi-projective model with strict normal crossings boundary, projective over X, with a specified isomorphism over a dense open and its full inverse image.
3. `Q478.Weak60.iso_window` (`src/TestWeak60Birational.lean`) finds a dense isomorphism locus. `Q478.Weak60.chow` (`src/TestWeak60Chow.lean`) uses graph closure. `Q478.Weak60.dominate` (`src/TestWeak60Resolution.lean`) constructs a map `a` from a new model to Y such that **the composite** `a ≫ p` resolves X in the stronger sense. The target is affine of finite type over ℂ. Affineness follows from the input chart via `Positive.Active.ChartFiniteType.fiber_affine` (`src/ChartFiniteType.lean`).
4. `Q478.Weak60.WeakPeriod.toSeven` (`src/TestWeak60Period.lean`) pulls the lifts back along `a` using `Positive.TheoremSix.Isolated.pull_pure` (`src/TheoremSixComparison.lean`). It preserves the original period map, arrow compatibility and finite fibres downstairs. `Q478.Weak60.weak_iff_seven` (`src/TestWeak60Equivalence.lean`) equates the two **existence** conditions on an affine atlas. It does not say that the original resolution already has the stronger properties.

**Conclusion.** In `src/TestPower60Enumeration.lean`, `Positive.TheoremSix.Descent56.no_projective_obstruction` uses `OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assembled` from `src/Q478HodgeAssembly.lean`. `Positive.TheoremSix.Descent56.program_isolated_or_klt` then extends the guarantee of any certificate enumerator. The earlier alternative of a bad model is eliminated, not added as a hypothesis. `effective_enumeration` gives one machine for certificates, original local lifts, isolated or quotient singularities, and isolated or general klt singularities. `Positive.TheoremSix.Descent56.theorem_6_1` selects the last guarantee.

In `src/TestWeak60Enumeration.lean`, `Q478.Weak60.of_enumerates` converts `Positive.Whole.ConnectedCurve.EnumeratesAfterResolution` (`src/TestGrowth55Hypothesis.lean`) to `Q478.Weak60.EnumeratesWeak` without changing the program, presentation, embedding, singularity test or answer. Thus `Q478.Weak60.theorem_6_1_weak` takes Hypothesis 2.1 and gives the enumerator and count for the general resolution convention. Neither an auxiliary resolution nor a comparison or vanishing theorem is machine input.

## §7 · Examples, failure of lifting and sharp dimensions

`Q478.TheoremSeven.Seven56.theorem_7_1_complete` (`src/TestSeven56.lean`) combines three distinct claims without an arithmetic hypothesis:

- `ArithmeticExamples`: an integral nonnormal affine surface and an integral normal affine threefold over ℤ[1/6], of relative dimensions two and three. Each has infinitely many distinct rational points extending over that ring.
- `PeriodExamples`: both original complex maps have finite fibres and lift locally after resolution. At the point with parameter 1/4 on each distinguished curve, even a local holomorphic lift of that map fails. The composite still has finite fibres on the specified surface resolution. On the threefold resolution it contracts curves. `same_refinements` and `failure_examples` in `src/TestSeven56Failure.lean` concern the same maps; finiteness is not asserted on every refinement.
- `ConeSingularities`: the **complex threefold** is log canonical but not klt, with an exceptional prime of discrepancy −1. This discrepancy statement is not about the arithmetic total space or every residue characteristic.

`Q478.TheoremSeven.Seven56.minima` in `src/TestSeven56Min.lean` gives least dimensions two for reduced bases and three for normal bases. The lower bounds are `Positive.Whole.Seven44.reduced_lower_bound` (`src/TestSeven44.lean`) and `Positive.Whole.Seven44.normal_lower_bound` (`src/TestComponent52Lower.lean`). `Realized` requires an arithmetic presentation, the resolution-period condition and infinitely many eligible generic classes. `failure_minima` in `src/TestSeven56Failure.lean` retains these conditions and also requires a failed lift. **Local failure by itself is not the lower-bound hypothesis.**

The paper states the bounds under Hypothesis 2.1; the Lean statements need no separate argument for it. `section_seven` retains general stack universes for the lower bounds and states the concrete minima at `.{0,0}`.

Finally, `finite_resolution` in `src/TestSeven56Min.lean` treats the extra demand of finite composite fibres on points. For a proper morphism between finite-type schemes over an algebraically closed field, this forces the morphism to be finite. The isomorphism conclusion additionally uses a reduced source, a normal target and birationality over that target.
