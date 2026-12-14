import Q473.CountBridge.SchemeHeightLocal
import Q473.HeightBridge.ChartCoordinates
import Q473.HeightBridge.RegularGerms

/-! Degree-zero presentations of regular functions for a closed projective model. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] [IsIntegral (Proj (quotientPieces I))]

local notation "Y" => Proj (quotientPieces I)

theorem vanish_normalized {P : Type} (ι : P → Projectivization k (D → k)) (i₀ : D)
    (hvanish : ∀ p (c : k) w, w ∈ I → MvPolynomial.eval (c • (ι p).rep) w = 0) :
    ∀ p w, w ∈ I → MvPolynomial.eval (projectiveCoords i₀ (ι p)) w = 0 := by
  intro p w hw
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _
    (projectiveCoords_ne_zero i₀ (ι p)) (ι p).rep_ne_zero).mp
      ((mk_projectiveCoords i₀ (ι p)).trans (ι p).mk_rep.symm)
  rw [← ha]
  exact hvanish p _ w hw

set_option backward.isDefEq.respectTransparency false in
theorem regular_quotient_fraction [Algebra k (Y).functionField]
    {P : Type} (x : P → D → k) (rational : P → (Spec (CommRingCat.of k) ⟶ Y))
    (vanish : ∀ p g, g ∈ I → MvPolynomial.eval (x p) g = 0)
    (point : ∀ p, ∃ i, ∃ hi : MvPolynomial.eval (x p) (MvPolynomial.X i) ≠ 0,
      rational p =
        Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) (MvPolynomial.X i)
          (quotientPointLift I (x p) (vanish p) (MvPolynomial.X i) hi)) ≫
        Proj.awayι (quotientPieces I) _
          (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos)
    (Q : MvPolynomial D k) {d : ℕ} (hQ : Q.IsHomogeneous d) (hd : 0 < d)
    [Nonempty (Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q))]
    (w : (Y).functionField) (hw : ∀ y ∈ Proj.basicOpen (quotientPieces I)
      (Ideal.Quotient.mkₐ k I Q), w ∈ ChartRings.stalkRing Y y) :
    StandardFraction x (SchemePoints.R rational) (SchemePoints.φ rational) Q d w := by
  obtain ⟨s, rfl⟩ := ChartRings.mem_range_of_forall_stalk Y _ w hw
  refine present_of_proj_chart (quotientPieces I) (Ideal.Quotient.mkₐ k I)
    (quotientPieces_mem I hQ) hd (fun _ => le_rfl) x rational
    (fun p hp => quotientPointLift I (x p) (vanish p) Q hp)
    (fun p hp N => quotientPointLift_eval I (x p) (vanish p) Q hp N) ?_ s
  intro p hp
  obtain ⟨i, hi, he⟩ := point p
  exact he.trans (quotient_chart_overlap I (x p) (vanish p) (MvPolynomial.X i) Q
    (MvPolynomial.isHomogeneous_X k i) one_pos hQ hd hi hp)

end Q473.CountBridge
