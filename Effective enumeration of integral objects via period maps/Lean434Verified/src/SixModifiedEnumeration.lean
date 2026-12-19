import SixModificationDescent
import WholeNormalFinite

/-!
# §6.1. From a modified period map to the arithmetic answer

A dense open section of a projective map to a smooth finite model suffices:
descend the flag germs first, then separate the branches by finiteness. The
model used in the arithmetic criterion is the relative normalization of the
given resolution. No tower, continuation datum or normality test is supplied.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix
namespace Isolated
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}
    {hr : L.Resolves i J.reduced.obj.π r}

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed

section Branches
variable [Countable Γ]

/-- A dense immersion into a smooth finite type scheme is an open immersion.
Use the scheme-theoretic image, so density only has to be checked on points. -/
private theorem open_of_dense_immersion {X : SchFT ℂ} [Smooth X.π] {U : Scheme.{0}}
    (k : U ⟶ X.X) [IsImmersion k] (dk : DenseRange k) : IsOpenImmersion k := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  have := k.isEmbedding.isInducing.noetherianSpace
  have := Smooth.isReduced X.π
  have : IsDominant k := ⟨dk⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant k
  have : IsIso k.imageι := (Scheme.isIso_subschemeι_iff_eq_bot k.ker).mpr k.ker_eq_bot
  rw [← k.toImage_imageι]
  infer_instance

/-- No condition on loops of the fibres of `t`, and no factorization of `t`
into blowups. Projectivity and the rational section come from the resolution.
The descended representative at one point of the finite model works on an
open neighbourhood of a whole connected component upstairs. -/
theorem continuesOff_of_smooth_factor {X : SchFT ℂ} [Smooth X.π]
    (ν : X ⟶ J.reduced.obj) [IsFinite ν.hom] (t : L.Y ⟶ X.X) (dt : DenseRange t)
    (sq : t ≫ ν.hom = r)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have : IsProjective (t ≫ ν.hom) := by rw [sq]; exact hr.projective
  have := IsProjective.of_comp t ν.hom
  have wt : t ≫ X.π = L.π := by rw [← ν.over,← Category.assoc,sq,hr.over]
  let k := L.j ≫ t
  have dk : DenseRange k := dt.comp L.dense t.continuous
  have ek : k ≫ ν.hom = i := by rw [show k = L.j ≫ t from rfl,Category.assoc,sq,hr.comm]
  have : IsImmersion (k ≫ ν.hom) := by rw [ek]; infer_instance
  have := IsImmersion.of_comp k ν.hom
  have := open_of_dense_immersion (X := X) k dk
  let obs := fun a : X.ratPt ↦ Subtype.val '' period (J.objPoints (ν.pt a))
  have comm : ν.pt ∘ t.an (s := Sp.pt (.id ℂ)) wt = r.an hr.over := by
    funext z
    apply Subtype.ext
    change ν.hom.pt (t.pt z.val) = r.pt z.val
    rw [← Scheme.pt.pt_comp,sq]
  have eq : obs ∘ t.an wt = fun z ↦ Subtype.val '' period (J.objPoints (r.an hr.over z)) := by
    funext z
    exact congrArg (fun x ↦ Subtype.val '' period (J.objPoints x)) (congrFun comm z)
  have flags : Prescribed.Lifts Γ (obs ∘ t.an wt) := by rw [eq]; exact hl.flags
  have down := FibreModification.lifts_of_projective_section t wt k dk L.j rfl hm flags
  intro x _ y hy
  let S := connectedComponentIn (r.an hr.over ⁻¹' {x}) y
  have hc : _root_.IsConnected S :=
    ⟨⟨y,mem_connectedComponentIn hy⟩,isPreconnected_connectedComponentIn⟩
  have sub : t.an wt '' S ⊆ ν.pt ⁻¹' {x} := by
    rintro _ ⟨z,hz,rfl⟩
    change (ν.pt ∘ t.an wt) z = x
    rw [comm]
    exact connectedComponentIn_subset (r.an hr.over ⁻¹' {x}) y hz
  have fin : (ν.pt ⁻¹' {x}).Finite := Set.finite_coe_iff.mp (ν.finite_pointsFiber x)
  have := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
  have im := hc.image _ (t.continuous_an wt).continuousOn
  obtain ⟨a,ha⟩ := im.nonempty
  have incl := im.isPreconnected.subset_connectedComponentIn ha sub
  rw [connectedComponentIn_eq_image (sub ha),connectedComponent_eq_singleton,image_singleton] at incl
  obtain ⟨O,ho,ha',B,hB,proj⟩ := down a
  have branch : Prescribed.ContinuesOn Γ obs {a} :=
    ⟨O,ho,singleton_subset_iff.mpr ha',B,hB,proj⟩
  rw [← eq]
  exact Prescribed.ContinuesOn.pull t wt branch (fun _ hz ↦ incl (mem_image_of_mem _ hz))

/-- Smoothness of the canonical finite model, not of the singular atlas or
of the resolution map. All morphisms are fixed by `hr`. -/
def SmoothBranches (hr : L.Resolves i J.reduced.obj.π r) : Prop :=
  letI := hr.projective
  letI := IsProjective.isProper r
  Smooth (r.fromNormalization ≫ J.reduced.obj.π)

/-- In characteristic zero the normalization of this proper map from a smooth
source is automatically finite. The given resolution itself need not be finite. -/
theorem continuesOff_of_smooth_normalization (hs : SmoothBranches hr)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := hr.projective
  have := IsProjective.isProper r
  have : Smooth (r ≫ J.reduced.obj.π) := by rw [hr.over]; infer_instance
  have hf := Positive.Whole.nf_fromNormalization r J.reduced.obj.π
  have : IsSFT (r.fromNormalization ≫ J.reduced.obj.π) := by constructor
  let X : SchFT ℂ := ⟨r.normalization,r.fromNormalization ≫ J.reduced.obj.π⟩
  let ν : X ⟶ J.reduced.obj := ⟨r.fromNormalization,rfl⟩
  have : Smooth X.π := hs
  have : IsFinite ν.hom := hf
  exact continuesOff_of_smooth_factor ν r.toNormalization r.toNormalization.denseRange
    r.toNormalization_fromNormalization hl
end Branches

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
open Q478.Cover Q478.Cover.BoundaryInertia Active.LogPullback
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

/-- Conditions on the atlas, group and original modification only. -/
structure ModifiedData (J : ComplexAtlas R) {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (hr : L.Resolves i J.reduced.obj.π r) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop where
  dense : DenseRange i
  dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0
  finite : ∀ d, (period ⁻¹' {d}).Finite
  arrows : ∀ r, period (J.source r) = period (J.target r)
  lift : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)
  smooth : SmoothBranches hr

namespace ModifiedData
variable [Countable Γ] (h : ModifiedData J hr hΓ period)

include h in
theorem continuation : ContinuationData J hr hΓ period :=
  ⟨h.dense,h.dim,h.finite,h.arrows,h.lift,continuesOff_of_smooth_normalization h.smooth h.lift⟩

/-- The frame is determined before testing positivity. This is just one
completion per actual normalized patch, not a choice of a successful frame. -/
def PositiveOnWindows [IsAffine R.U] (h : ModifiedData J hr hΓ period) : Prop :=
  letI := D.flagAction b Γ hΓ
  letI := finiteDimensional_real b
  ∀ P : ImmersedPatch J, ∃ Y : WindowCompletion P.patch.O,
    Big (logCanonical Y.T.π ((h.continuation.normalizedFrame P).maxBoundary Y.tori))

end ModifiedData

/-- A geometric alternative to supplying a normality/continuation criterion. -/
inductive ModifiedReduction (J : ComplexAtlas R) : Prop where
  | zero (hd : topologicalKrullDim R.U ≤ 0)
  | isolated {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {hr : L.Resolves i J.reduced.obj.π r}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
      {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}
      (h : ModifiedData J hr hΓ period) (big : ∀ [IsAffine R.U], h.PositiveOnWindows)

theorem ModifiedReduction.ready [IsAffine R.U] (input : ModifiedReduction J)
    (P : ImmersedPatch J) : WindowReady P := by
  cases input with
  | zero hd => exact (no_patch_of_dim_zero hd P).elim
  | isolated h big => exact h.continuation.ready_of_normalizedFrame P (big P)

#print axioms continuesOff_of_smooth_factor
#print axioms continuesOff_of_smooth_normalization
#print axioms ModifiedData.continuation
#print axioms ModifiedReduction.ready
end Isolated
end Positive.TheoremSix
end

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v
namespace Positive.Output.PlaceReduction
open PlaceBoundary
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

/-- Feed the original chart and one geometric embedding directly to the fixed
arithmetic program. Neither a successful code nor a certificate is an input. -/
theorem theorem_6_1_of_modification :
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
      (∃ ρ : K →+* ℂ,
        letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        TheoremSix.Isolated.ModifiedReduction (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,reduction⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (Sp.map ρ ≫ h.generic) := by
    have := ChartFiniteType.obj_affine T
    have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
      ChartFiniteType.fiber_affine T _
    exact normalStep_of_reduced_relative (RelativeDiagonal.scalarAtlas D _) reduction.ready
  obtain ⟨l,hl,exactL⟩ := program_correct.{u,v} c _
    (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
      hv H hq hE (PlaceFiber.normal_of_embedding K h.generic ρ progress))
  exact answer_of_exact hl exactL

#print axioms theorem_6_1_of_modification
end Positive.Output.PlaceReduction
end
