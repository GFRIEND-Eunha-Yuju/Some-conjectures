import TestComponent52Close

/-! # §7: dimension at least three on a normal complex fibre
The input of the enumeration is constructed, not assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Q478.Res Q478.Res.Glue Positive.Active Positive.PathGeneration
open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.Whole.Seven44
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep

open Positive.TheoremSix.Isolated Positive.TheoremSix.Isolated.Normal50
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
private theorem three_le_of_two_lt {x : WithBot ℕ∞} (h : 2 < x) : 3 ≤ x := by
  obtain ⟨n,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
  have hn : (2 : ℕ∞) < n := WithBot.coe_lt_coe.mp (by simpa using h)
  have ht : (3 : ℕ∞) ≤ n := by
    convert (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mpr hn using 1
    norm_num
  simpa using (WithBot.coe_le_coe.mpr ht : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ↑n)

section Affine
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D)

include t in
/-- No input code, geometric certificate or termination oracle is a premise. -/
theorem finite_of_normal_surface (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2)
    (hp : letI := affine_sft D (Sp.map ρ ≫ h.generic)
      SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) :
    Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  obtain ⟨_,a,_⟩ := theorem_6_1_normal_surface.{u,v} c K rows d w k r v p q E
    unitCode invCode rep S h D F t U A B T hv H hq hE ρ hn hd hp
  exact a.finite
end Affine

/-- Every embedding with the stated period data gives the bound on the
original complex atlas. Normality is tested before reduction. -/
def NormalLowerBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
    (S : Finset (FinPlace K)) (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (_ : Tests F D) (ρ : K →+* ℂ),
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U →
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory) →
    3 ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U

theorem normal_lower_bound : NormalLowerBound.{u,v} := by
  intro K _ rows S h D _ _ _ F _ _ t ρ
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hn hp hinf
  apply three_le_of_two_lt
  apply lt_of_not_ge
  intro dim
  exact (not_finite_iff_infinite.mpr hinf) (finite_of_normal_surface h D F t ρ hn dim hp)

/-- Direct chart form. The original operation equations imply the groupoid
laws; affineness and finite type likewise do not have to be passed in. -/
theorem normal_lower_bound_of_equations
    {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    {D : Atlas (placeOpen K (products rows)).toScheme}
    {F : Target.{v,u} (placeOpen K (products rows)).toScheme}
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D) {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) {e : Fin d → U} {i : Fin d → A}
    {p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U} (H : OperationEquations T e i p)
    (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U)
    (hp : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)))
    (hinf : Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory)) :
    3 ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U := by
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  have := ChartFiniteType.obj_affine T
  have := ChartFiniteType.projection_sft T
  exact normal_lower_bound.{u,v} K rows S h D F t ρ hn hp hinf

#print axioms finite_of_normal_surface
#print axioms normal_lower_bound
#print axioms normal_lower_bound_of_equations
end Positive.Whole.Seven44
end
