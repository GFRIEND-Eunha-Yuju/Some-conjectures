import Q473.HeightBridge.GradedEvaluation

/-!
# Standard-open presentations for a homogeneous coordinate ring

Evaluation of polynomial functions vanishing on the equations descends
to the quotient. At a point of the standard open its chart equation is
a unit, so evaluation extends to the localization. Restricting to degree
zero gives the chart point used to compute the value of a section.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Q473.Height

variable {P D k : Type} [Field k]

/-- Evaluation through the homogeneous coordinate ring and its localization. -/
def quotientPointLift (I : Ideal (MvPolynomial D k)) (x : D → k)
    (vanish : ∀ g ∈ I, MvPolynomial.eval x g = 0)
    (Q : MvPolynomial D k) (hp : MvPolynomial.eval x Q ≠ 0) :
    Localization.Away (Ideal.Quotient.mkₐ k I Q) →+* k :=
  IsLocalization.Away.lift (Ideal.Quotient.mkₐ k I Q)
    (g := Ideal.Quotient.lift I (MvPolynomial.eval x) vanish)
    (isUnit_iff_ne_zero.mpr (by
      change Ideal.Quotient.lift I (MvPolynomial.eval x) vanish (Ideal.Quotient.mk I Q) ≠ 0
      rwa [Ideal.Quotient.lift_mk]))

theorem quotientPointLift_eval (I : Ideal (MvPolynomial D k)) (x : D → k)
    (vanish : ∀ g ∈ I, MvPolynomial.eval x g = 0)
    (Q : MvPolynomial D k) (hp : MvPolynomial.eval x Q ≠ 0) (N : MvPolynomial D k) :
    quotientPointLift I x vanish Q hp (algebraMap (MvPolynomial D k ⧸ I) _
      (Ideal.Quotient.mkₐ k I N)) = MvPolynomial.eval x N := by
  unfold quotientPointLift
  rw [IsLocalization.Away.lift_eq]
  exact Ideal.Quotient.lift_mk I (MvPolynomial.eval x) vanish

/-- The degree pieces are the images of homogeneous polynomial spaces. -/
def quotientPieces (I : Ideal (MvPolynomial D k)) (n : ℕ) :
    Submodule k (MvPolynomial D k ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule D k n).map (Ideal.Quotient.mkₐ k I).toLinearMap

theorem quotientPieces_mem (I : Ideal (MvPolynomial D k))
    {Q : MvPolynomial D k} {d : ℕ} (hQ : Q.IsHomogeneous d) :
    Ideal.Quotient.mkₐ k I Q ∈ quotientPieces I d :=
  Submodule.mem_map.mpr ⟨Q, hQ, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every element of a chart algebra consisting of regular sections has
the presentation required by the uniform local bounds. The only point
identity is the factorization through the specified affine chart. -/
theorem present_of_quotient_chart (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] [IsIntegral (Proj (quotientPieces I))]
    [Algebra k (Proj (quotientPieces I)).functionField]
    (Q : MvPolynomial D k) {d : ℕ} (hQ : Q.IsHomogeneous d) (hd : 0 < d)
    [Nonempty (Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q))]
    (x : P → D → k)
    (rational : P → (Spec (CommRingCat.of k) ⟶ Proj (quotientPieces I)))
    (vanish : ∀ p g, g ∈ I → MvPolynomial.eval (x p) g = 0)
    (hpoint : ∀ p hp, rational p =
      Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) Q
        (quotientPointLift I (x p) (vanish p) Q hp)) ≫
      Proj.awayι (quotientPieces I) (Ideal.Quotient.mkₐ k I Q)
        (quotientPieces_mem I hQ) hd)
    (L : Subalgebra k (Proj (quotientPieces I)).functionField)
    (hL : ∀ z : L, z.val ∈ (algebraMap
      Γ(Proj (quotientPieces I), Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q))
      (Proj (quotientPieces I)).functionField).range) :
    ∀ z : L, StandardFraction x (SchemePoints.R rational) (SchemePoints.φ rational)
      Q d z.val := by
  intro z
  obtain ⟨s, hs⟩ := hL z
  rw [← hs]
  exact present_of_proj_chart (quotientPieces I) (Ideal.Quotient.mkₐ k I)
    (quotientPieces_mem I hQ) hd (fun _ => le_rfl) x rational
    (fun p hp => quotientPointLift I (x p) (vanish p) Q hp)
    (fun p hp N => quotientPointLift_eval I (x p) (vanish p) Q hp N) hpoint s

end Q473.Height
