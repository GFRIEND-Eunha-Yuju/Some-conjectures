import TestIsolated44Rank
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}

section Charts
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {obs : π.An s₀ → Set (D.Domain b)}
    (H : ∀ x, Representative D b Γ hΓ obs x)

def flags (i x : π.An s₀) : Flag (D.model b) := ((H i).F x).val

theorem continuation [Smooth π] (i) :
    letI := D.flagAction b Γ hΓ
    chartContinuation Γ ((patch H i).domRestrict (flags H i)) := by
  let := D.flagAction b Γ hΓ
  intro g O ho hn e z
  obtain ⟨x,hx⟩ := hn
  have eq : branch H i g =ᶠ[𝓝 x.val] branch H i 1 := by
    filter_upwards [((op H i).isOpenMap_subtype_val _ ho).eventually_mem
      (show x.val ∈ Subtype.val '' O from ⟨x,hx,rfl⟩)] with y hy
    obtain ⟨u,hu,rfl⟩ := hy
    simpa only [branch,one_smul] using (show g • ((H i).F u.val).val = ((H i).F u.val).val from e u hu)
  have h := horizontal_eqOn (op H i) isPreconnected_connectedComponentIn
    (horizontal H i g) (horizontal H i 1) x.property eq z.property
  change g • ((H i).F z.val).val = ((H i).F z.val).val
  simpa only [branch,one_smul] using h

theorem objectLeg [Smooth π] [Countable Γ] :
    letI := D.flagAction b Γ hΓ
    Leg Γ (patch H) (flags H) id id := by
  let := D.flagAction b Γ hΓ
  let := D.domainAction b Γ hΓ
  let := smooth_lpc π s₀
  have he : HasOpenImagePart (id : π.An s₀ → π.An s₀) :=
    fun O ho hn ↦ ⟨O,ho,hn,fun x hx ↦ ⟨x,hx,rfl⟩⟩
  refine ⟨op H,continuation H,continuous_id,continuous_id,he,he,?_⟩
  intro i j y hi hj
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  obtain ⟨O,⟨ho,hyo,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
    (((op H j).inter (op H i)).mem_nhds ⟨hj,hi⟩)
  obtain ⟨g,eg⟩ := Prescribed.overlap (F := branch H j 1) (G := fun z ↦ ((H i).F z).val)
    hm ho hc (fun z hz ↦ horizontal H j 1 z (hs hz).1)
    (fun z hz ↦ (H i).hor z (sub H i (hs hz).2)) (by
      intro z hz
      rw [orbit H j 1 z (hs hz).1,← Pure.forget_orbit D b Γ hΓ,
        (H i).proj z (sub H i (hs hz).2)])
  refine ⟨g,?_⟩
  filter_upwards [ho.eventually_mem hyo] with z hz
  change g • ((H i).F z).val = ((H j).F z).val
  simpa only [branch,one_smul] using (eg hz).symm
end Charts

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} {period : J.obj.ratPt → Set (D.Domain b)}
    (E : A.Arrows)

theorem resolvedLeg {H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x}
    (tr : E.Transitions H) :
    letI := D.flagAction b Γ hΓ
    Leg Γ (patch H) (flags H) E.srcUp E.tgtUp := by
  let := D.flagAction b Γ hΓ
  let := D.domainAction b Γ hΓ
  let := smooth_lpc E.T.π s₀
  refine ⟨op H,continuation H,E.cont_srcUp,E.cont_tgtUp,E.endpoint_images.1,E.endpoint_images.2,?_⟩
  intro i j z hi hj
  obtain ⟨O,⟨ho,hz,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
    ((((H i).op.preimage E.cont_srcUp).inter ((H j).op.preimage E.cont_tgtUp)).mem_nhds
      ⟨sub H i hi,sub H j hj⟩)
  obtain ⟨g,hg⟩ := tr i j O ho hc (fun _ h ↦ (hs h).1) (fun _ h ↦ (hs h).2)
  refine ⟨g⁻¹,?_⟩
  filter_upwards [ho.eventually_mem hz] with y hy
  exact congrArg Subtype.val (show g⁻¹ • (H i).F (E.srcUp y) = (H j).F (E.tgtUp y) by
    rw [show (H i).F (E.srcUp y) = g • (H j).F (E.tgtUp y) from hg y hy,inv_smul_smul])

/-- The source version, which detects equality of conjugations on a triple overlap. -/
theorem source_images : HasOpenImagePart (E.srcUp ∘ E.composite) := by
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  obtain ⟨ov,dv,cq,sq,iq,_⟩ := analytic_resolution A.resolves s₀ A.dense
  obtain ⟨pd,sd,id',dd⟩ := E.refinement
  refine NodeCharts.image_part_of_square pd sd E.pair_open_dense.1 id' dd cq.continuous
    sq ov dv iq (su.isOpenMap.comp (ArrowGraph.open_fst tv.continuous su.isOpenMap)) ?_
  intro z
  simp only [Function.comp_apply,E.srcUp_eq,(E.lift_eq z).2.2]
  exact I.composition.src _

/-- Neither model is assumed affine. -/
def model {Y : Scheme.{0}} (π : Y ⟶ Sp ℂ) [IsQuasiProjective π] : SchFT ℂ := by
  have := IsQuasiProjective.isSeparated π
  have := IsQuasiProjective.locallyOfFiniteType π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  have : IsSFT π := {}
  exact ⟨Y,π⟩

abbrev source : model E.T.π ⟶ model A.N.π := ⟨E.u,E.wu⟩
abbrev target : model E.T.π ⟶ model A.N.π := ⟨E.v,E.wv⟩

def nerve : Nerve (source E) (target E) where
  units := E.down ⁻¹' range I.identityPt
  hasUnit x := by
    obtain ⟨r,hs,ht,hd⟩ := E.unit_exists x
    exact ⟨r,⟨_,hd.symm⟩,hs,ht⟩
  same _ h := (E.unit_germ h).eq_of_nhds
  pairs := E.Nerve₂
  fst := E.first
  snd := E.second
  mul := E.composite
  middle := congrFun E.middle
  left z := (congrFun E.start z).symm
  right z := (congrFun E.finish z).symm


section Construct
variable [Countable Γ] {H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x}
    (n : ℕ) [TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n)]
    [DiscreteTopology (Block W n ≃ₗ[ℝ] Block W n)]

/-- Block diagonal transport with the actual centralizer of each chart in
its corresponding block (`Leg.active`), trivial in the remaining blocks. -/
abbrev AtlasFrames (H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x) :=
  letI := D.flagAction b Γ hΓ
  Frames (nerve E) (patch H) (blocks W n Γ (patch H) (flags H) id id)
    (blocks W n Γ (patch H) (flags H) E.srcUp E.tgtUp)

theorem construct (tr : E.Transitions H) : Nonempty (AtlasFrames E n H) := by
  let := D.flagAction b Γ hΓ
  have O := objectLeg H
  have L := resolvedLeg E tr
  refine frames_of_matrices (nerve E) (op H) (fun x ↦ ⟨x,mem H x⟩) _ (O.block_continuous W n)
    ?_ ?_ _ (L.block_continuous W n) ?_ ?_ ?_
  · intro i x hx
    unfold blocks
    refine (congrArg (assemble W n) ?_).trans (map_one _)
    funext d
    exact O.unit W (Std d.val) (r := x) hx Filter.EventuallyEq.rfl
  · intro i j k x hi hj hk
    unfold blocks
    rw [← map_mul]
    apply congrArg (assemble W n)
    funext d
    let M := Std d.val
    exact ((O.carries W M (r := x) hi hj).mul (O.carries W M (r := x) hj hk)).eq
      (O.carries W M (r := x) hi hk) O.cont O.hs ((op H i).eventually_mem hi)
  · intro i j i' j' r hi hj hi' hj'
    unfold blocks
    rw [← map_mul,← map_mul]
    apply congrArg (assemble W n)
    funext d
    exact L.change_square W (Std d.val) O i j i' j' r hi hj hi' hj'
  · intro r hr i hi
    unfold blocks
    refine (congrArg (assemble W n) ?_).trans (map_one _)
    funext d
    exact L.unit W (Std d.val) (r := r) hi (E.unit_germ hr)
  · intro z i j k hi hj hk
    unfold blocks
    rw [← map_mul]
    apply congrArg (assemble W n)
    funext d
    exact L.comp W (Std d.val) (N := E.Nerve₂) E.cont_first E.cont_second E.cont_composite
      E.start E.middle E.finish (source_images E) z i j k hi hj hk
end Construct

/-- Work on the entire positive part of the modification; `A.W` appears only
in the rank statements, never in the base of the finite étale model. -/
def Whole (E : A.Arrows) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
  ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x, E.Transitions H ∧
    (∀ i (g : Γ), ChartHorizontal (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i) (branch H i g) ∧
      ChartImmersion (patch H i ∩ A.W) (branch H i g)) ∧
    ∀ n : ℕ, letI : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
             ∃ F : AtlasFrames E n H, Reductions F

/-- No new linear, rank, finiteness-of-orbits or groupoid input. -/
theorem whole [Countable Γ] [IsFinite f.hom] (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (global : E.Global D b Γ hΓ period) : Whole E D b Γ hΓ period := by
  obtain ⟨H,_,_,tr,_⟩ := global
  refine ⟨H,tr,NodeEnd.branch_charts A hf H,?_⟩
  intro n
  let : TopologicalSpace (Block W n ≃ₗ[ℝ] Block W n) := ⊥
  have : DiscreteTopology (Block W n ≃ₗ[ℝ] Block W n) := ⟨rfl⟩
  have : Smooth (model A.N.π).π := inferInstanceAs (Smooth A.N.π)
  have := finiteDimensional_real b
  obtain ⟨F⟩ := construct E n tr
  exact ⟨F,F.reductions⟩

/-- Starting with the resolution over the smooth locus: construct the actual
modification, resolved arrows, and the common family of finite frame covers. -/
theorem isolated_frames [IsAffine R.U] [Countable Γ]
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (I : ComplexAtlas B) [AlgebraicGeometry.IsReduced I.obj.X]
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) :
    ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
      ∃ (A : Part S.complex J (S.inc ≫ f) hp) (E : A.Arrows),
        S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧ IsOpen A.W ∧ Dense A.W ∧
        Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
        Whole E D b Γ hΓ period := by
  obtain ⟨S,hzero,A,E,sat,_,rank,_,_,g⟩ :=
    isolated_nodes_on_smooth_locus hp dim hf ha hl I f l hu hv
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  exact ⟨S,hzero,A,E,sat,(A.fibres hf).1,(A.fibres hf).2.1,rank,whole E hf g⟩

end Positive.TheoremSix.Isolated.Frame44
