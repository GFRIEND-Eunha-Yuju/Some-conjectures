import Q473.CountBridge.SchemeHeightProj
import Q473.CountBridge.QuotientCharts
import Q473.HeightBridge.QuotientFiniteCover
import Q473.HeightBridge.ProjectiveRatios
import Q473.HeightBridge.ChartPointFamily
import Q473.HeightBridge.CanonicalCoordinates
import Q473.HeightBridge.ProjGeneration

/-! Building the chart data from a homogeneous quotient of a polynomial ring. -/

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {k D : Type} [Field k] [NumberField k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))]

local notation "Y" => Proj (quotientPieces I)

theorem scheme_nontrivial_of_positive (X : Scheme.{0}) (h : 0 < topologicalKrullDim X) :
    Nontrivial X := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · letI : Subsingleton X := hX
    exact (not_le.mpr h (topologicalKrullDim_zero_of_discreteTopology X)).elim
  · exact hX

variable [Algebra k (Proj (quotientPieces I)).functionField]
    [CharZero (Proj (quotientPieces I)).functionField] {n : ℕ}

/-- Only affine covers subordinate to the standard coordinate opens are needed. -/
def QuotientHilbertInput (n : ℕ) : Prop :=
  ∀ (i₀ : D) [Nonempty (coordinateOpen I i₀)] (A : Type) [Fintype A] [Nonempty A]
    (opens : A → (Y).Opens) (j : A → D),
    (∀ a, IsAffineOpen (opens a)) → (∀ a, (opens a : Set Y).Nonempty) →
    (∀ x : Y, ∃ a, x ∈ opens a) → (∀ a, opens a ≤ coordinateOpen I (j a)) →
    HyperplaneHilbertInput (k := k) Y n opens (fun a => genericRatio I i₀ (j a))

set_option backward.isDefEq.respectTransparency false in
theorem chartData_of_quotient (z : Y ⟶ ptSpec k) [Smooth z]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (hc : CorrectScalars I z)
    (scalar : algebraMap k (Y).functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ (Y).germToFunctionField ⊤).hom)
    (b : Basis (Fin (n+1)) (Y).functionField Ω[(Y).functionField⁄k])
    (localData : ∀ p : Y, ∃ U : (Y).Opens, p ∈ U ∧ ∃ f : Fin (n+1) → (Y).functionField,
      ∀ x ∈ U, StalkDlogAt Y x f)
    (finite : PluricanonicalFinite (X := Y) b) (hilbert : QuotientHilbertInput I n) :
    ProjectiveChartData z n b := by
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
  refine chartData_of_local_bases z b scalar (coordinateOpen I i₀)
    (Proj.isAffineOpen_basicOpen (quotientPieces I) _
      (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i₀)) one_pos)
    (ratioSection I i₀) gen ι hinj i₀
    (coordinate_self I i₀ (ratioSection I i₀) (ratioSection_spec I i₀)) hchart
    I hI Q d hQ vanish (projective_cover_of_quotient_cover I Q cover)
    opens affine hne cover f basis j ?_ ?_ ?_ finite ?_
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

end Q473.CountBridge
