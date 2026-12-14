import Q473.CountBridge.SchemeHeightSections
import Q473.CountBridge.SchemeHeightGeometry

/-! Non-density for smooth general-type homogeneous quotient models. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))]

local notation "Y" => Proj (quotientPieces I)

section Frames
variable [Algebra k (Proj (quotientPieces I)).functionField]
    [CharZero (Proj (quotientPieces I)).functionField] {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem not_dense_of_quotient_bases [Nontrivial Y] (z : Y ⟶ ptSpec k) [Smooth z] [IsSeparated z]
    (external : FixedRelativeJacobianAt k)
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (hc : CorrectScalars I z)
    (scalar : algebraMap k (Y).functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ (Y).germToFunctionField ⊤).hom)
    (b : Basis (Fin (n+1)) (Y).functionField Ω[(Y).functionField⁄k])
    (localData : ∀ p : Y, ∃ U : (Y).Opens, p ∈ U ∧ ∃ f : Fin (n+1) → (Y).functionField,
      ∀ x ∈ U, StalkDlogAt Y x f)
    {c : ℝ} (positive : 0 < c) (growth : CanonicalGrowthData z n b c) (hilbert : QuotientHilbertInput I n) :
    ¬ Dense (sectionPoints z) := by
  classical
  letI : ∀ i, Algebra k Γ(Y, coordinateOpen I i) :=
    fun i => ChartDomain.chartAlgebra z (coordinateOpen I i)
  obtain ⟨i₀, h₀⟩ := exists_coordinateOpen I (genericPoint Y)
  letI : Nonempty (coordinateOpen I i₀) := ⟨⟨_, h₀⟩⟩
  have hfixed (i : D) (p : AllSections z)
      (hp : SchemePoints.point (sectionFamily z) p ∈ coordinateOpen I i) (c : k) :
      SchemePoints.spec (sectionFamily z) (coordinateOpen I i) p hp (algebraMap k _ c) = c :=
    chartAlgebra_fixed z (sectionFamily z) (fun t => t.property) (coordinateOpen I i) p hp c
  obtain ⟨ι, hinj, vanish, point, hchart⟩ :=
    projective_point_family I (sectionFamily z) hI (fun _ _ h => Subtype.ext h) i₀
      (fun p => exists_coordinateOpen I _) (ratioSection I) hfixed hc (ratioSection_spec I)
  have gen : Function.Surjective (MvPolynomial.aeval (R := k) (ratioSection I i₀)) := by
    have h := coordinate_generators I i₀ (ratioSection I i₀) (hc i₀) (ratioSection_spec I i₀)
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    intro w
    change w ∈ (MvPolynomial.aeval (R := k) (ratioSection I i₀)).range
    rw [h]
    trivial
  obtain ⟨A, finiteA, nonemptyA, Q, d, j, f, hQ, hd, hne, cover, hj, basis⟩ :=
    quotient_finite_cover I (fun x t => StalkDlogAt Y x t) localData
  let opens (a : A) := Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))
  have affine (a : A) : IsAffineOpen (opens a) :=
    Proj.isAffineOpen_basicOpen (quotientPieces I) _ (quotientPieces_mem I (hQ a)) (hd a)
  refine not_dense_of_local_bases z external b scalar (coordinateOpen I i₀)
    (Proj.isAffineOpen_basicOpen (quotientPieces I) _
      (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i₀)) one_pos)
    (ratioSection I i₀) gen ι hinj i₀
    (coordinate_self I i₀ (ratioSection I i₀) (ratioSection_spec I i₀)) hchart
    I hI Q d hQ vanish (projective_cover_of_quotient_cover I Q cover)
    opens affine hne cover f basis j ?_ ?_ ?_ positive growth ?_
    (hilbert i₀ A opens j affine hne cover hj)
  · intro a
    obtain ⟨y, hy⟩ := hne a
    letI : Nonempty (coordinateOpen I (j a)) := ⟨⟨y, hj a hy⟩⟩
    exact genericRatio_ne_zero I i₀ (j a)
  · intro a i y hy
    exact genericRatio_regular I i₀ (j a) i y (hj a hy)
  · intro a w hw
    obtain ⟨y, hy⟩ := hne a
    letI : Nonempty (opens a) := ⟨⟨y, hy⟩⟩
    exact regular_quotient_fraction I (fun p => projectiveCoords i₀ (ι p)) (sectionFamily z)
      (projectiveCoords_vanish I i₀ ι vanish) point (Q a) (hQ a) (hd a) w hw
  · intro L chart overlap hH σ
    letI : ∀ a, Nonempty (opens a) :=
      fun a => ⟨⟨(hne a).choose, (hne a).choose_spec⟩⟩
    letI : ∀ a, Nonempty (coordinateOpen I (j a)) :=
      fun a => ⟨⟨(hne a).choose, hj a (hne a).choose_spec⟩⟩
    refine pointwise_generation_on_proj (quotientPieces I)
      (fun a => Ideal.Quotient.mkₐ k I (Q a)) d (fun a => quotientPieces_mem I (hQ a)) hd
      (fun a => Ideal.Quotient.mkₐ k I (MvPolynomial.X (j a)))
      (fun a => quotientPieces_mem I (MvPolynomial.isHomogeneous_X k (j a)))
      hj L σ chart overlap ?_
    intro u v
    rw [genericElem_ratio, hH]
    change genericRatio I (j v) (j u) = genericRatio I i₀ (j u) / genericRatio I i₀ (j v)
    rw [eq_div_iff (genericRatio_ne_zero I i₀ (j v)), mul_comm, genericRatio_mul]


end Frames

/-- The arithmetic relative Jacobian theorem and the ordinary Hilbert
theorem on a hyperplane suffice. No dimension assumption on the full
pluricanonical section spaces occurs here. -/
theorem not_dense_quotient_of_fixed_jacobian
    (external : FixedRelativeJacobianAt k)
    (serre : ProjectiveHyperplaneTheorems) (z : Y ⟶ ptSpec k)
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (hc : CorrectScalars I z) (g : SmoothGeneralType z) :
    ¬ Dense (sectionPoints z) := by
  letI : Nontrivial Y := scheme_nontrivial_of_positive Y g.positive
  letI : IsProper z := g.proper
  letI : Smooth z := g.smooth
  letI : CharZero (Y).functionField := ChartDomain.fieldCharZero z
  obtain ⟨a, scalar, n, b, c, pos, growth⟩ := g.growth
  letI : Algebra k (Y).functionField := a
  exact not_dense_of_quotient_bases I z external hI hc scalar b
    (stalkDlog_of_smooth z scalar b) pos growth (serre I z hI g.smooth hc scalar n b)

/-- The varying-field version specializes to the fixed ground field. -/
theorem not_dense_quotient_of_hilbert
    (external : Atlas.RelativeJacobianBound (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (serre : ProjectiveHyperplaneTheorems) (z : Y ⟶ ptSpec k)
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (hc : CorrectScalars I z) (g : SmoothGeneralType z) :
    ¬ Dense (sectionPoints z) :=
  not_dense_quotient_of_fixed_jacobian I (fixedRelativeJacobian_of_varying external k)
    serre z hI hc g

end Q473.CountBridge
