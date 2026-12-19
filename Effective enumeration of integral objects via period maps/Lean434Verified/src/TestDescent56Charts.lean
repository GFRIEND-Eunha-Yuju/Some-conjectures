import TestDescent56Detector

/-! Recover the pure chart data, including transversality on every branch,
from germs in the original compact dual. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading GenericQuotient
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

open Isolated Isolated.Normal46 Isolated.Normal50
open Positive.ResolutionFinite Positive.ResolutionArrows OAI.NumberTheory.Vojta.Geometry
section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
omit [Countable Γ] in
/-- No substitution of the group obtained from an internal basis. -/
theorem charts_of_flags (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    (hat : letI := H.flagAction β Γ hΓ
      ∀ x, AtFlag (I := J.reduced) Γ (fun y ↦ Subtype.val '' period (J.objPoints y)) x) :
    ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L := by
  let := H.domainAction β Γ hΓ
  let := H.flagAction β Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  choose U B ho hx hp hor using hat
  have pure (i) (x : U i) : H.Pure β (B i x.val).fil := by
    have mem : B i x.val ∈ Subtype.val '' period (J.objPoints x.val) := by
      have proj : MulAction.orbit Γ (B i x.val) = Subtype.val '' period (J.objPoints x.val) := (hp i _ x.property).2
      rw [← proj]
      exact MulAction.mem_orbit_self _
    obtain ⟨F,_,h⟩ := mem
    rw [← h]
    exact F.property
  let v (i) (x : U i) : H.Domain β := ⟨B i x.val,pure i x⟩
  have eq (i) (x : U i) : MulAction.orbit Γ (v i x) = period (J.objPoints x.val) := by
    apply Subtype.val_injective.image_injective
    rw [Pure.forget_orbit H β Γ hΓ]
    exact (hp i _ x.property).2
  refine ⟨{ Index := J.reduced.obj.ratPt, dom := U, isOpen := ho, cover := fun x ↦ ⟨x,hx x⟩,
            val := v, hol := ?_, discrete := ?_, transverse := ?_, orbits := ?_ },eq⟩
  · exact fun i x ↦ regAt_subtype.mpr ((hp i _ x.property).1.comp regAt_subtype_val)
  · intro i d
    apply Set.Finite.isDiscrete
    apply ((hf (MulAction.orbit Γ d)).preimage
      (J.objPoints.injective.comp (Subtype.val_injective (p := U i))).injOn).subset
    intro y hy
    change v i y = d at hy
    change period (J.objPoints y.val) = MulAction.orbit Γ d
    rw [← eq i y,hy]
  · intro i Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    have hhor := (horizontal_iff_griffiths ((hp i _ hu).1.comp hφ)).mp (hor i _ _ hφ hu)
    refine ⟨_,c,hc,?_⟩
    intro u k t ht hm'
    change fderiv ℂ t (c y) u ∈ (B i (j y)).fil (k-1)
    have hd' := hhor u k t ht (hm'.mono fun _ hw ↦ hw.choose_spec)
    simpa only [Function.comp_apply,c.left_inv hc] using hd'
  · intro i j r hi hj
    rw [eq,eq,J.objPoints_source,J.objPoints_target]
    exact ha (J.arrPoints r)

/-- Failure of the actual pure chart conclusion forces a large prime branch
in a finite normal cover. No isolated-singularity hypothesis is used. -/
theorem large_of_failure [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (no : ¬ ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L) :
    ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
      x.val.support ∉ range i ∧ ∃ n : ℕ, n.Prime ∧ LargePrime i J.reduced.obj.π x n := by
  let := H.flagAction β Γ hΓ
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  obtain ⟨x,hx⟩ := not_forall.mp (mt (charts_of_flags (Γ := Γ) (hΓ := hΓ) hf ha) no)
  obtain ⟨hs,hi,det⟩ := finite_obstruction hn hp hd hl hx
  obtain ⟨a,ha'⟩ := (KltFibre.connected_of_normal hp hd hn x).nonempty
  let z : ↥(p.an hp.over ⁻¹' {x}) := ⟨a,ha'⟩
  obtain ⟨Q,γ,hγ⟩ := det z
  obtain ⟨n,pr,dvd⟩ := prime_factor z Q γ hγ
  exact ⟨x,hs,hi,n,pr,large_of_factor hp hd x z Q n pr dvd⟩

#print axioms charts_of_flags
#print axioms large_of_failure
end Given
end Positive.TheoremSix.Descent56
