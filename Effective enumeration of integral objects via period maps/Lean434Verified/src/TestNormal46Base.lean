import TestNormal46Arithmetic

/-! # Locating the exceptional obstruction on the original normal surface

The centre is fixed *before* the resolution. In particular changing the
isomorphism open or the representatives upstairs cannot remove the obstruction
to descent. This is not an obstruction to working on the modification itself. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive Positive.PathGeneration Positive.Active
open Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.ConnectedCurve Positive.TransportAdapter
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}

/-- The image of the very same failed node germ is a singular centre on the
reduced base. No assumption that a node map is étale is needed. -/
theorem Exceptional.centre {P : ImmersedPatch J} (fail : Exceptional hΓ period P) :
    letI := D.flagAction b Γ hΓ
    ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
      ¬ AtFlag (I := J.reduced) Γ (fun y ↦ Subtype.val '' period (J.objPoints y)) x := by
  let := D.flagAction b Γ hΓ
  obtain ⟨_,_,z,hz,_,no,_⟩ := fail
  let f := J.objPoints.symm ∘ P.f.pt
  have hol (y) : HolAt f y := (J.hol_objPoints_symm _).comp (P.f.regAt_pt y)
  refine ⟨f z,fun h ↦ hz ?_,?_⟩
  · exact ⟨⟨_,h⟩,rfl⟩
  rintro ⟨U,F,ho,hx,proj,hor⟩
  apply no
  refine ⟨f ⁻¹' U,F ∘ f,ho.preimage (continuous_iff_continuousAt.mpr fun y ↦
    (hol y).continuousAt),hx,fun y hy ↦ ⟨(proj _ hy).1.comp (hol y),?_⟩,?_⟩
  · exact (proj (f y) hy).2.trans (by simp only [f,Function.comp_apply,Homeomorph.apply_symm_apply])
  · intro n φ t hφ ht
    exact hor (f ∘ φ) t ((hol _).comp hφ) ht

section Reindex
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {j : Y ⟶ X} [IsOpenImmersion j]
    (N : Resolution.Model (j ≫ π))

private theorem reindex_range : range (j.isoOpensRange.inv ≫ N.j) = range N.j := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨j.isoOpensRange.inv z,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := j.isoOpensRange.inv.surjective z
    exact ⟨w,rfl⟩

/-- Change only the parametrization of the dense open. In particular the
projective map, source, boundary divisors and fibres are definitionally unchanged. -/
def asOpen : Resolution.Model (j.opensRange.ι ≫ π) :=
  ⟨N.Y,N.π,j.isoOpensRange.inv ≫ N.j,by rw [Category.assoc,N.over,← Category.assoc,
    j.isoOpensRange_inv_comp],by rw [DenseRange,reindex_range]; exact N.dense,
    N.n,N.V,N.snc,N.irreducible,fun y ↦ by rw [reindex_range]; exact N.range y⟩

theorem resolves_asOpen {q : N.Y ⟶ X} (hq : N.Resolves j π q) :
    (asOpen N).Resolves j.opensRange.ι π q := by
  refine ⟨hq.projective,hq.projective_comp,hq.over,?_,?_,?_⟩
  · change (j.isoOpensRange.inv ≫ N.j) ≫ q = _
    rw [Category.assoc,hq.comm,j.isoOpensRange_inv_comp]
  · change q ⁻¹' range j.opensRange.ι = range (j.isoOpensRange.inv ≫ N.j)
    rw [reindex_range,j.opensRange.range_ι]
    exact hq.preimage
  · have h := (IsPullback.id_vert j.isoOpensRange.inv).paste_horiz hq.isPullback
    rw [j.isoOpensRange_inv_comp] at h
    exact h
end Reindex

/-- A purely geometric consequence, independent of the period and the sheet
system. The quantifier covers *all* resolution opens, including the input. -/
def CurveAt (J : ComplexAtlas R) (x : J.reduced.obj.ratPt) : Prop :=
  ∀ {Y : Scheme.{0}} {j : Y ⟶ J.reduced.obj.X} [IsOpenImmersion j]
    {N : Resolution.Model (j ≫ J.reduced.obj.π)} {q : N.Y ⟶ J.reduced.obj.X}
    (hq : N.Resolves j J.reduced.obj.π q), DenseRange j →
    x.val.support ∉ range j ∧ topologicalKrullDim (q.fiber x.val.support) = 1 ∧
    (q.an hq.over ⁻¹' {x}).Infinite ∧ ¬ VanishingLoops (q.an hq.over ⁻¹' {x}) ∧
    ∀ a : ↥(q.an hq.over ⁻¹' {x}), ¬ Function.Injective
      (FundamentalGroup.map (⟨q.an hq.over,q.continuous_an hq.over⟩ :
        C(N.π.An s₀,J.reduced.obj.ratPt)) a.val)

/-- The same singular point persists, not merely some point depending on the
chosen resolution. No lift from the exceptional fibre to the base is assumed. -/
theorem curve_of_no_flag [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {x : J.reduced.obj.ratPt} (no : letI := D.flagAction b Γ hΓ
      ¬ AtFlag (I := J.reduced) Γ (fun y ↦ Subtype.val '' period (J.objPoints y)) x) :
    CurveAt J x := by
  let := D.flagAction b Γ hΓ
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have dim := (isolated J hn hd).2
  intro Y j _ N q hq hj
  let M := asOpen N
  have hm : M.Resolves j.opensRange.ι J.reduced.obj.π q := resolves_asOpen N hq
  have dense : DenseRange j.opensRange.ι := by rw [DenseRange,j.opensRange.range_ι]; exact hj
  let H := nodeRepresentatives (I := J.reduced) dim hr hi hl J.reductionObj hm
  have fail := mt (atFlag_iff_liftsLoops (I := J.reduced) (obs := period ∘ J.objPoints)
    hn hm dense H x).mpr no
  have nv : ¬ VanishingLoops (q.an hq.over ⁻¹' {x}) := fun h ↦
    fail (NodeCharts.liftsLoops_of_vanishing H h)
  have outside : x.val.support ∉ range j := fun h ↦ nv (loops_on_open hq hj h)
  have inf : (q.an hq.over ⁻¹' {x}).Infinite := by
    intro fin
    have : IsSFT J.reduced.obj.π := J.reduced.objFT
    have := IsQuasiProjective.isSeparated N.π
    obtain ⟨_,_,he,hrm⟩ := SliceEvaluation.removal J.reduced (by rw [← N.over]; infer_instance) hj hn
    have hc := resolution_connected hq hj he.embed.continuous hrm x
    obtain ⟨y,hy⟩ := hc.nonempty
    obtain ⟨O,ho,hyo,F,hor,proj⟩ := (pure_on_node_test (I := J.reduced) dim hr hi hl
      J.reductionObj q hq.over).flags y
    apply no
    apply (atFlag_iff_continues_on_resolution (I := J.reduced) (G := Γ)
      (obs := fun y ↦ Subtype.val '' period (J.objPoints y)) hn hm dense x).mpr
    refine ⟨O,ho,?_,F,hor,proj⟩
    have := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
    have sub := hc.isPreconnected.subset_connectedComponentIn hy (Subset.refl (q.an hq.over ⁻¹' {x}))
    rw [connectedComponentIn_eq_image hy,connectedComponent_eq_singleton,image_singleton] at sub
    exact sub.trans (singleton_subset_iff.mpr hyo)
  have hred := (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd
  refine ⟨outside,fibre_dim (I := J.reduced) hm hred outside inf,inf,nv,?_⟩
  exact fun a inj ↦ nv (vanishing_of_injective ⟨q.an hq.over,q.continuous_an hq.over⟩ (x := x) a inj)

#print axioms Exceptional.centre
#print axioms resolves_asOpen
#print axioms curve_of_no_flag
end Positive.TheoremSix.Isolated.Normal46
end
