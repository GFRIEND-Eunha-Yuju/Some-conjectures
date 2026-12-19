import GenusAfterResolution40
import SevenExplicit

/-! # §7: the reduced-base dimension bound

Use only the curve program. The arithmetic input is constructed from the
original affine groupoid, independently of the embedding and the resolution.
Finiteness refers to isomorphism classes after restriction to the generic fibre.
-/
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

/-- The period hypothesis without any dimension restriction. Finite fibres
are imposed on the original map, not on its pullback to the resolution. -/
inductive SevenPeriod {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | resolved {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))

theorem SevenPeriod.toCurve {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    (hp : SevenPeriod J) (dim : topologicalKrullDim R.U ≤ 1) : CurveAfterResolution J := by
  cases hp with
  | resolved hr hi hf ha hl => exact .resolved dim hr hi hf ha hl

private theorem two_le_of_one_lt {x : WithBot ℕ∞} (h : 1 < x) : 2 ≤ x := by
  obtain ⟨n,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
  have hn : (1 : ℕ∞) < n := WithBot.coe_lt_coe.mp (by simpa using h)
  have ht : (2 : ℕ∞) ≤ n := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr hn
  simpa using (WithBot.coe_le_coe.mpr ht : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ↑n)

section Affine
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (t : Tests F D)

omit [GroupoidLaws D] in
/-- The complex fibre is of separated finite type by the original presentation. -/
theorem affine_sft (b : Sp ℂ ⟶ (placeOpen K (products rows)).toScheme) :
    IsSFT (pullback.fst b D.p) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  exact ChartFiniteType.pullback_sft T b

include t in
/-- No input code, geometric certificate or termination oracle is a premise. -/
theorem finite_of_curve (ρ : K →+* ℂ)
    (hp : letI := affine_sft D (Sp.map ρ ≫ h.generic)
      CurveAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) :
    Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  let := coefficients T
  obtain ⟨r,v,p,q,E,unitCode,invCode,hv,H,hq,hE⟩ := exists_original_codes T
  obtain ⟨c,rep⟩ := exists_input K rows v p q E unitCode invCode
  obtain ⟨_,a,_⟩ := theorem_6_1_curve_after_resolution.{u,v} c K rows d w k r v p q E
    unitCode invCode rep S h D F t U A B T hv H hq hE ⟨ρ,hp⟩
  exact a.finite
end Affine

/-- Every embedding with the stated period data gives the bound on the
original complex atlas. Even reducedness need not be supplied separately. -/
def ReducedLowerBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
    (S : Finset (FinPlace K)) (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p]
    (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
    [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
    (_ : Tests F D) (ρ : K →+* ℂ),
    letI := affine_sft D (Sp.map ρ ≫ h.generic)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory) →
    2 ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U

theorem reduced_lower_bound : ReducedLowerBound.{u,v} := by
  intro K _ rows S h D _ _ _ F _ _ t ρ
  let := affine_sft D (Sp.map ρ ≫ h.generic)
  intro hp hinf
  apply two_le_of_one_lt
  apply lt_of_not_ge
  intro dim
  exact (not_finite_iff_infinite.mpr hinf) (finite_of_curve h D F t ρ (hp.toCurve dim))

/-- Direct chart form. The original operation equations imply the groupoid
laws; affineness and finite type likewise do not have to be passed in. -/
theorem reduced_lower_bound_of_equations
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
    (hp : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
      SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)))
    (hinf : Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory)) :
    2 ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U := by
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  have := ChartFiniteType.obj_affine T
  have := ChartFiniteType.projection_sft T
  exact reduced_lower_bound.{u,v} K rows S h D F t ρ hp hinf

#print axioms reduced_lower_bound_of_equations
#print axioms finite_of_curve
#print axioms reduced_lower_bound
end Positive.Whole.Seven44

namespace Q478.TheoremSeven
open Positive.Whole.Seven44
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Twelve.LegendreProduct

/-- The upper bound is the original surface, with actual extending rational
points, not an existential placeholder for a counterexample. -/
def SurfaceWitness : Prop :=
    (IsDomain (XRing Ground) ∧ ¬ IsIntegrallyClosed (XRing Ground) ∧
      (constX Ground).FaithfullyFlat ∧ (constX Ground).FinitePresentation) ∧
    (∀ (K : Type) [Field K] [Algebra Ground K],
      IsPullback (Sp.map (Fibre.changeX (algebraMap Ground K))) (pX K) (pX Ground)
        (Sp.map (algebraMap Ground K)) ∧
      IsReduced (XSpec K) ∧ ¬ IsIntegrallyClosed (XRing K) ∧
      ringKrullDim (XRing K) = 2 ∧ topologicalKrullDim (XSpec K) = 2) ∧
    {p : Sp ℚ ⟶ XSpec Ground | p ≫ pX Ground = Spec.algebraMap Ground ℚ ∧
      ∃ e : Sp Ground ⟶ XSpec Ground, e ≫ pX Ground = 𝟙 _ ∧
        Spec.algebraMap Ground ℚ ≫ e = p}.Infinite ∧
    (∃ h : IsUnit (6 : ℂ), ResolutionFacts ℂ h) ∧
    Continuous Joint.siegel ∧ (∀ q, {x | Joint.siegel x = q}.Finite) ∧
    (∀ y, Horizontal (Joint.siegel ∘ Fibre.normalize) y) ∧
    (∀ q, {y | Joint.siegel (Fibre.normalize y) = q}.Finite) ∧
    ∃ p, Joint.Extends p ∧ ¬ Lift Joint.siegel (Joint.complexify p)

theorem surface_witness : SurfaceWitness := by
  obtain ⟨hs,_,hd,_,_,hr,_⟩ := theorem_7_1_explicit
  refine ⟨hs,?_,infinite_extending_sections.1,hr,two_failures_of_lifting.1⟩
  intro K _ _
  obtain ⟨hdom,hn,dim⟩ := (arithmetic_field_fibres K).1
  refine ⟨(hd K).1,?_,hn,dim,?_⟩
  · change IsReduced (Spec (CommRingCat.of (XRing K)))
    infer_instance
  · change topologicalKrullDim (PrimeSpectrum (XRing K)) = 2
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,dim]

/-- §7, reduced case: exclusion below two and attainment by the concrete
surface, in the respective stack and scheme formulations. -/
theorem reduced_minimality : ReducedLowerBound.{u,v} ∧ SurfaceWitness :=
  ⟨reduced_lower_bound, surface_witness⟩

#print axioms surface_witness
#print axioms reduced_minimality
end Q478.TheoremSeven
end
