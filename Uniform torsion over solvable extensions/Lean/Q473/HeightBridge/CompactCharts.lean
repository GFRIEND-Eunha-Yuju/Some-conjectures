import Q473.HeightBridge.LocalCompact
import Q473.HeightBridge.Residue

/-! Continuous local extensions on standard homogeneous opens. -/

open Filter
open scoped Topology

namespace Q473.Height

variable {P D A k F K : Type*} [Field k] [Field F] [Algebra k F] [NormedField K]

/-- The regular functions on each chart are represented by homogeneous
fractions of degree zero. The evaluation identities use the original coordinates. -/
structure StandardOpenCharts (Lchart : A → Subalgebra k F)
    (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (embed : k →+* K) (x : P → D → k) (admissible : P → Prop) where
  equationIndex : Type
  equations : equationIndex → MvPolynomial D K
  homogeneous : ∀ e, ∃ n, (equations e).IsHomogeneous n
  vanishes : ∀ p e, MvPolynomial.eval (embed ∘ x p) (equations e) = 0
  denominator : A → MvPolynomial D K
  degree : A → ℕ
  denominator_hom : ∀ a, (denominator a).IsHomogeneous (degree a)
  cover : ∀ y ∈ normalizedLocus (fun e y => MvPolynomial.eval y (equations e)),
    ∃ a, MvPolynomial.eval y (denominator a) ≠ 0
  exponent : ∀ a, Lchart a → ℕ
  numerator : ∀ a, Lchart a → MvPolynomial D K
  numerator_hom : ∀ a z, (numerator a z).IsHomogeneous (degree a * exponent a z)
  represents : ∀ p, admissible p → ∀ a,
    MvPolynomial.eval (embed ∘ x p) (denominator a) ≠ 0 → ∀ z : Lchart a,
      embed (residueEval R φ z.val p) =
        MvPolynomial.eval (embed ∘ x p) (numerator a z) /
          MvPolynomial.eval (embed ∘ x p) (denominator a) ^ exponent a z

/-- Each point has a single neighborhood for all functions on its chart. -/
structure CompactChartExtensions (K D : Type*) [NormedField K]
    (Lchart : A → Subalgebra k F) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (v : AbsoluteValue k ℝ) (admissible : P → Prop) where
  s : Set (D → K)
  hs : IsCompact s
  lift : P → D → K
  hlift : ∀ p, lift p ∈ s
  valid : (D → K) → A → Prop
  ext : ∀ a, Lchart a → (D → K) → ℝ
  hlocal : ∀ y ∈ s, ∃ a, (∀ᶠ w in 𝓝 y, valid w a) ∧
    ∀ z : Lchart a, ContinuousAt (ext a z) y
  hagrees : ∀ p, admissible p → ∀ a, valid (lift p) a → ∀ z : Lchart a,
    v (residueEval R φ z.val p) = ext a z (lift p)

theorem homogeneous_quotient_smul {N Q : MvPolynomial D K} {d r : ℕ}
    (hN : N.IsHomogeneous (d * r)) (hQ : Q.IsHomogeneous d)
    {c : K} (hc : c ≠ 0) (y : D → K) :
    MvPolynomial.eval (c • y) N / MvPolynomial.eval (c • y) Q ^ r =
      MvPolynomial.eval y N / MvPolynomial.eval y Q ^ r := by
  rw [hN.eval_smul c y, hQ.eval_smul c y, pow_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero r (pow_ne_zero d hc))]

theorem continuousAt_polynomial_quotient_norm (N Q : MvPolynomial D K) (r : ℕ)
    {y : D → K} (hy : MvPolynomial.eval y Q ≠ 0) :
    ContinuousAt (fun w => ‖MvPolynomial.eval w N / MvPolynomial.eval w Q ^ r‖) y := by
  have hN : ContinuousAt (fun w => MvPolynomial.eval w N) y :=
    (MvPolynomial.continuous_eval N).continuousAt
  have hQ : ContinuousAt (fun w => MvPolynomial.eval w Q) y :=
    (MvPolynomial.continuous_eval Q).continuousAt
  exact (hN.div (hQ.pow r) (pow_ne_zero r hy)).norm

namespace StandardOpenCharts

variable {Lchart : A → Subalgebra k F} {R : P → Subring F} {φ : ∀ p, R p →+* k}
    {embed : k →+* K} {x : P → D → k} {admissible : P → Prop}

/-- Evaluate the affine fractions on the compact normalized zero locus. -/
theorem nonempty_compact [Fintype D] [ProperSpace K]
    (charts : StandardOpenCharts Lchart R φ embed x admissible)
    (v : AbsoluteValue k ℝ) (hnorm : ∀ z, ‖embed z‖ = v z) (hx : ∀ p, x p ≠ 0) :
    Nonempty (CompactChartExtensions K D Lchart R φ v admissible) := by
  classical
  have hn (p : P) : embed ∘ x p ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hx p)
    intro he
    have hz : embed (x p j) = 0 := congrFun he j
    exact hj (embed.injective (hz.trans (map_zero embed).symm))
  choose c hc hrep using (fun p => exists_normalized_polynomial_rep charts.equations
    charts.homogeneous (embed ∘ x p) (hn p) (charts.vanishes p))
  refine ⟨{
    s := normalizedLocus (fun e y => MvPolynomial.eval y (charts.equations e))
    hs := isCompact_normalized_polynomial_locus charts.equations
    lift := fun p => c p • (embed ∘ x p)
    hlift := hrep
    valid := fun y a => MvPolynomial.eval y (charts.denominator a) ≠ 0
    ext := fun a z y => ‖MvPolynomial.eval y (charts.numerator a z) /
      MvPolynomial.eval y (charts.denominator a) ^ charts.exponent a z‖
    hlocal := ?_
    hagrees := ?_ }⟩
  · intro y hy
    obtain ⟨a, ha⟩ := charts.cover y hy
    refine ⟨a, ?_, fun z => continuousAt_polynomial_quotient_norm
      (charts.numerator a z) (charts.denominator a) (charts.exponent a z) ha⟩
    have hclosed : IsClosed {w : D → K | MvPolynomial.eval w (charts.denominator a) = 0} :=
      isClosed_eq (MvPolynomial.continuous_eval (charts.denominator a)) continuous_const
    exact hclosed.isOpen_compl.mem_nhds ha
  · intro p hp a ha z
    have hd : MvPolynomial.eval (embed ∘ x p) (charts.denominator a) ≠ 0 := by
      intro hz
      apply ha
      rw [(charts.denominator_hom a).eval_smul, hz, mul_zero]
    rw [← hnorm, charts.represents p hp a hd z,
      homogeneous_quotient_smul (charts.numerator_hom a z) (charts.denominator_hom a)
        (hc p) (embed ∘ x p)]

noncomputable def toCompact [Fintype D] [ProperSpace K]
    (charts : StandardOpenCharts Lchart R φ embed x admissible)
    (v : AbsoluteValue k ℝ) (hnorm : ∀ z, ‖embed z‖ = v z) (hx : ∀ p, x p ≠ 0) :
    CompactChartExtensions K D Lchart R φ v admissible :=
  Classical.choice (charts.nonempty_compact v hnorm hx)

end StandardOpenCharts

end Q473.Height
