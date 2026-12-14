import Q473.HeightBridge.QuotientGrading

/-!
# Presentations for a family of standard charts

The statement matches the input to the standard-open estimates. No
nonemptiness assumption on the charts is needed. If a chart contains
none of the specified points the fraction condition is vacuous.
-/

open AlgebraicGeometry CategoryTheory

namespace Q473.Height

set_option backward.isDefEq.respectTransparency false in
theorem present_of_quotient_charts {k D A P : Type} [Field k]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] [Algebra k (Proj (quotientPieces I)).functionField]
    (Q : A → MvPolynomial D k) (d : A → ℕ)
    (hq : ∀ a, (Q a).IsHomogeneous (d a)) (hd : ∀ a, 0 < d a)
    (x : P → D → k)
    (rational : P → (Spec (CommRingCat.of k) ⟶ Proj (quotientPieces I)))
    (vanish : ∀ p (c : k) g, g ∈ I → MvPolynomial.eval (c • x p) g = 0)
    (hpoint : ∀ a p hp, rational p =
      Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) (Q a)
        (quotientPointLift I (x p) (fun g hg => by simpa using vanish p 1 g hg) (Q a) hp)) ≫
      Proj.awayι (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))
        (quotientPieces_mem I (hq a)) (hd a))
    (L : A → Subalgebra k (Proj (quotientPieces I)).functionField)
    (hL : ∀ a [h : Nonempty (Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a)))],
      ∀ z : L a, z.val ∈ (algebraMap
        Γ(Proj (quotientPieces I), Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a)))
        (Proj (quotientPieces I)).functionField).range) :
    ∀ a (z : L a), ∃ (r : ℕ) (N : MvPolynomial D k), N.IsHomogeneous (d a * r) ∧
      ∀ p, MvPolynomial.eval (x p) (Q a) ≠ 0 →
        z.val ∈ SchemePoints.R rational p ∧
        residueEval (SchemePoints.R rational) (SchemePoints.φ rational) z.val p =
          MvPolynomial.eval (x p) N / MvPolynomial.eval (x p) (Q a) ^ r := by
  intro a z
  by_cases hex : ∃ p, MvPolynomial.eval (x p) (Q a) ≠ 0
  · obtain ⟨p, hp⟩ := hex
    have hmem : SchemePoints.point rational p ∈
        Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a)) := by
      unfold SchemePoints.point
      rw [hpoint a p hp, ← Proj.opensRange_awayι _ _ (quotientPieces_mem I (hq a)) (hd a)]
      exact ⟨_, rfl⟩
    let _ : Nonempty (Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))) :=
      ⟨⟨_, hmem⟩⟩
    exact present_of_quotient_chart I (Q a) (hq a) (hd a) x rational
      (fun p g hg => by simpa using vanish p 1 g hg) (hpoint a) (L a) (hL a) z
  · exact ⟨0, 0, MvPolynomial.isHomogeneous_zero D k _, fun p hp => (hex ⟨p, hp⟩).elim⟩

end Q473.Height
