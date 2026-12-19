import GenusClassification40
import SixModifiedGeometry

/-! # §6.1 in dimension at most one, with lifts only after resolution

The obstruction in `curve_patches_or_obstruction` includes a smooth integral
projective genus-zero curve which is not a projective line. Classification
excludes it without using the missed projection or the degree bound. The
arithmetic program receives only the original equations, not the resolution.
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

namespace Positive.Whole
section Geometry
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  (ρ : K →+* ℂ) {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]
  (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
  {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
  {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
  {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries H.Q}
  {period : J.obj.ratPt → Set (H.Domain β)} [Countable Γ]

include ρ P in
/-- One complex place and the original period lift on a resolution suffice. -/
theorem curve_patches_of_after_resolution (d : topologicalKrullDim R.U ≤ 1)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ComplexPatches D b := by
  refine (curve_patches_or_obstruction ρ P d hr hi hf ha hl).resolve_right ?_
  rintro ⟨_,Y,hI,hS,hP,dim,hz,_,notLine⟩
  exact notLine (CurvePeriod.genus_zero_iso Y dim hz)

include ρ P in
/-- The corresponding certificate criterion on an arbitrary relative atlas. -/
theorem curve_condition_of_after_resolution [QuasiCompact D.t] [QuasiSeparated D.t]
    (d : topologicalKrullDim R.U ≤ 1)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    CertificateCondition D b :=
  condition_of_complex (curve_patches_of_after_resolution ρ P d hr hi hf ha hl)
end Geometry
end Positive.Whole

namespace Positive.TheoremSix
/-- The promise at one embedding. In dimension zero there are no positive
nodes to test. Otherwise ask for the period on the original atlas, and for
local horizontal lifts only on the indicated resolution of its reduction. -/
inductive CurveAfterResolution {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | zero (d : topologicalKrullDim R.U ≤ 0)
  | resolved {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (d : topologicalKrullDim R.U ≤ 1)
      (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
end Positive.TheoremSix

namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep

section Chart
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Use the actual scalar extension of the arithmetic chart. All affineness
and finite type conditions come from the chart itself. -/
theorem chart_patches_of_curve_after_resolution (ρ : K →+* ℂ)
    (h : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      CurveAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : ComplexPatches D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  cases h with
  | zero hd =>
    intro Z z α e hc _ pos
    let v := pullback.fst z (Sp.map ρ)
    let y := pullback.snd z (Sp.map ρ)
    have sq := IsPullback.of_hasPullback z (Sp.map ρ)
    have ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p := by
      rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
    have := node_relative_closed_baseChange e sq ec
    exact ((positive_field_pullback sq pos).not_ge
      ((pullback.lift y (v ≫ α) ec).dim_le_of_locallyQuasiFinite.trans hd)).elim
  | resolved dim hr hi hf ha hl =>
    obtain ⟨haff,hft⟩ := node_projection_of_chart T
    have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
    exact curve_patches_of_after_resolution ρ (RelativeDiagonal.scalarAtlas D _) dim hr hi hf ha hl

theorem chart_condition_of_curve_after_resolution (ρ : K →+* ℂ)
    (h : letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
      CurveAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b :=
  chart_condition_of_complex T (chart_patches_of_curve_after_resolution T b ρ h)
end Chart

/-- §6.1 for curves: the fixed certificate program returns the unique exact
answer for every arithmetic presentation satisfying the promise at one place. -/
theorem theorem_6_1_curve_after_resolution :
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      (∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        CurveAfterResolution (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,lift⟩
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (chart_condition_of_curve_after_resolution T h.generic ρ lift)

/-- The existing one-embedding interface, for the very same program. -/
theorem covers_curve_after_resolution :
    CoversSomeEmbedding.{u,v} program.{u,v} CurveAfterResolution := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨l,a,_⟩ := theorem_6_1_curve_after_resolution.{u,v} c K rows d w k r v p q E unitCode
    invCode rep S h D F t U A B T hv H hq hE lift
  exact ⟨l,a.reply,a.toExactList,a.normal,(run_success a.reply).2⟩

/-- The program and its counter are fixed before the embedding, the period
and the choice of resolution. The certificate interface remains available. -/
theorem curve_after_resolution_enumeration :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ CoversSomeEmbedding.{u,v} g CurveAfterResolution :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_of_condition,covers_curve_after_resolution⟩

end Positive.Whole
end
