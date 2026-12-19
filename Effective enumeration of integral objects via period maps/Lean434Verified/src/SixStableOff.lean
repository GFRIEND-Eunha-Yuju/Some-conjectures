import IsolatedNodeReduction

/-!
# §6. Normalization at a single germ on a comparison fibre

`FixedNear` tests every representative of every nearby orbit. For continuation we
only need the stabilizer of one value to fix one horizontal germ through it, at
one point of the contracted fibre. The normalized germs then agree along the
whole fibre. We do not infer this stabilizer condition from single-valuedness.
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
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Prescribed
open Q478.Res.LiftGerm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {Γ : Type} [Group Γ] [Countable Γ] [MulAction Γ (Flag M)]
    {K : Type} [Field K] {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} {s : (Sp K).pt ℂ}
    {obs : ρ.An s → Set (Flag M)} {a : Flag M} {y : ρ.An s} {S : Set (ρ.An s)}

/-- Only this branch, not its other translates, is tested. Each stabilizing
translation is allowed its own neighbourhood. -/
def RigidBranchAt (Γ : Type) [Group Γ] [MulAction Γ (Flag M)]
    (obs : ρ.An s → Set (Flag M)) (y : ρ.An s) (a : Flag M) : Prop :=
  ∃ U : Set (ρ.An s), IsOpen U ∧ y ∈ U ∧ ∃ F : ρ.An s → Flag M,
    HorizontalInCharts F U ∧ (∀ t ∈ U, MulAction.orbit Γ (F t) = obs t) ∧ F y = a ∧
      ∀ g : Γ, g • a = a → ∀ᶠ t in 𝓝 y, g • F t = F t

omit [Countable Γ] [FiniteDimensional ℂ V] in
private theorem normalized_lift (hm : Translates Γ M) (h : Lifts Γ obs) (ha : a ∈ obs y) :
    ∃ U : Set (ρ.An s), IsOpen U ∧ y ∈ U ∧ ∃ F : ρ.An s → Flag M,
      HorizontalInCharts F U ∧ (∀ t ∈ U, MulAction.orbit Γ (F t) = obs t) ∧ F y = a := by
  obtain ⟨U,ho,hy,F,hF,hq⟩ := h y
  rw [← hq y hy] at ha
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp ha
  exact ⟨U,ho,hy,_,translate hm hF g,fun t ht ↦ (MulAction.orbit_smul g _).trans (hq t ht),hg⟩

omit [Countable Γ] [FiniteDimensional ℂ V] in
/-- With the supplied lifts, the old test implies the single-branch test. -/
theorem FixedNear.rigidBranchAt (ha : FixedNear Γ obs y a) (hm : Translates Γ M)
    (h : Lifts Γ obs) : RigidBranchAt Γ obs y a := by
  obtain ⟨U,ho,hy,F,hF,hq,e⟩ := normalized_lift hm h ha.1
  refine ⟨U,ho,hy,F,hF,hq,e,fun g hg ↦ ?_⟩
  filter_upwards [ho.eventually_mem hy,ha.2 g hg] with t ht hgt
  apply hgt
  rw [← hq t ht]
  exact MulAction.mem_orbit_self _

omit [Countable Γ] [FiniteDimensional ℂ V] in
theorem RigidBranchAt.mem (h : RigidBranchAt Γ obs y a) : a ∈ obs y := by
  obtain ⟨_,_,hy,_,_,hq,e,_⟩ := h
  rw [← hq y hy, ← e]
  exact MulAction.mem_orbit_self _

section Propagation
variable [LocallyConnectedSpace (ρ.An s)] {U W : Set (ρ.An s)} {F G : ρ.An s → Flag M}

/-- The overlap translation fixes the common value, so it fixes the germ of
`G`. No uniqueness of the translation, nor freeness, is needed. -/
private theorem normalized_eq (hm : Translates Γ M)
    (ho : IsOpen U) (hy : y ∈ U) (hF : HorizontalInCharts F U)
    (hq : ∀ t ∈ U, MulAction.orbit Γ (F t) = obs t) (e : F y = a)
    (wo : IsOpen W) (wy : y ∈ W) (hG : HorizontalInCharts G W)
    (wq : ∀ t ∈ W, MulAction.orbit Γ (G t) = obs t) (d : G y = a)
    (rig : ∀ g : Γ, g • a = a → ∀ᶠ t in 𝓝 y, g • G t = G t) : F =ᶠ[𝓝 y] G := by
  obtain ⟨D,⟨hd,hyD,cd⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
    ((ho.inter wo).mem_nhds ⟨hy,wy⟩)
  obtain ⟨g,eg⟩ := overlap (F := F) (G := G) hm hd cd
    (fun t ht ↦ hF t (sub ht).1) (fun t ht ↦ hG t (sub ht).2)
    (fun t ht ↦ (hq t (sub ht).1).trans (wq t (sub ht).2).symm)
  have fix : g • a = a := (congrArg (g • ·) d.symm).trans ((eg hyD).symm.trans e)
  filter_upwards [hd.eventually_mem hyD,rig g fix] with t ht he
  exact (eg ht).trans he

/-- In a connected lifting chart every translation fixing the normalized value
fixes the entire branch, as soon as it fixes one normalized germ. -/
theorem RigidBranchAt.eqOn (h : RigidBranchAt Γ obs y a) (hm : Translates Γ M)
    (ho : IsOpen U) (hc : _root_.IsPreconnected U) (hy : y ∈ U)
    (hF : HorizontalInCharts F U) (hq : ∀ t ∈ U, MulAction.orbit Γ (F t) = obs t)
    (e : F y = a) (g : Γ) (hg : g • a = a) : EqOn (fun t ↦ g • F t) F U := by
  obtain ⟨W,wo,wy,G,hG,wq,d,rig⟩ := h
  have eq := normalized_eq hm ho hy hF hq e wo wy hG wq d rig
  refine horizontal_eqOn ho hc (translate hm hF g) hF hy ?_
  filter_upwards [eq,rig g hg] with t ht hf
  exact (congrArg (g • ·) ht).trans (hf.trans ht.symm)

/-- Relative local constancy on a compact fibre. The compact connected image
is Hausdorff, so continuous real functions separate its points. -/
private theorem constant_on_fibre {T E : Type} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [LocallyConnectedSpace T] [TopologicalSpace E] [T2Space E]
    {x : T} {f : T → E} {N : Set T} (hn : N ∈ 𝓝 x) (hf : ContinuousOn f N)
    (cnt : (f '' N).Countable) : ∀ᶠ z in 𝓝 x, f z = f x := by
  obtain ⟨D,hd,hcl,sub⟩ := exists_mem_nhds_isClosed_subset hn
  obtain ⟨O,⟨ho,hx,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hd
  have hsub := (closure_minimal hs hcl).trans sub
  let L := f '' closure O
  have : CompactSpace L := isCompact_iff_compactSpace.mp
    (isClosed_closure.isCompact.image_of_continuousOn (hf.mono hsub))
  have : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp
    (hc.isPreconnected.closure.image f (hf.mono hsub))
  have : Countable L := (cnt.mono (image_mono hsub)).to_subtype
  filter_upwards [ho.eventually_mem hx] with z hz
  let v (t) (ht : t ∈ O) : L := ⟨f t,mem_image_of_mem f (subset_closure ht)⟩
  suffices v z hz = v x hx from congrArg Subtype.val this
  by_contra ne
  obtain ⟨u,hu,sep⟩ := separatesPoints_continuous_of_t35Space ne
  exact sep (Q478.Res.countableConnectedImage isPreconnected_univ (show Continuous u from hu)
    ((countable_range u).mono (image_subset_range _ _))
    (mem_image_of_mem u (mem_univ _)) (mem_image_of_mem u (mem_univ _)))

variable [T2Space (ρ.An s)] [LocallyConnectedSpace S]

omit [LocallyConnectedSpace (ρ.An s)] in
private theorem normalized_near (hk : IsCompact S) (ha : ∀ t ∈ S, a ∈ obs t)
    (p : S) (ho : IsOpen U) (hp : p.val ∈ U) (hF : HorizontalInCharts F U)
    (hq : ∀ t ∈ U, MulAction.orbit Γ (F t) = obs t) (e : F p.val = a) :
    ∀ᶠ z : S in 𝓝 p, z.val ∈ U ∧ F z.val = a := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let N := (Subtype.val : S → ρ.An s) ⁻¹' U
  have hn : N ∈ 𝓝 p := continuous_subtype_val.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)
  have cnt : ((F ∘ Subtype.val) '' N).Countable := by
    apply (Set.countable_range fun k : Γ ↦ k • a).mono
    rintro _ ⟨t,ht,rfl⟩
    have ht' := ha t.val t.property
    rw [← hq t.val ht] at ht'
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp ht'
    exact ⟨g⁻¹,(congrArg (g⁻¹ • ·) hg.symm).trans (inv_smul_smul g _)⟩
  have eq := constant_on_fibre hn (hF.continuousOn.comp continuous_subtype_val.continuousOn
    (show MapsTo (Subtype.val : S → ρ.An s) N U from fun _ ht ↦ ht)) cnt
  filter_upwards [hn,eq] with z hz he
  exact ⟨hz,he.trans e⟩

/-- On a contracted connected fibre, one rigid germ suffices. In each connected
chart its value is locally constant *on the fibre*, while rigidity propagates
on the ambient chart. This makes the good locus both open and closed. -/
theorem rigidBranchAt_fibre (hm : Translates Γ M) (h : Lifts Γ obs) (hk : IsCompact S)
    (hc : _root_.IsConnected S) (ha : ∀ t ∈ S, a ∈ obs t)
    (seed : ∃ t ∈ S, RigidBranchAt Γ obs t a) : ∀ t ∈ S, RigidBranchAt Γ obs t a := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  let P (p : S) := RigidBranchAt Γ obs p.val a
  have near (p : S) : ∀ᶠ z in 𝓝 p, (P p → P z) ∧ (P z → P p) := by
    obtain ⟨W,wo,wp,F,hF,hq,e⟩ := normalized_lift hm h (ha p.val p.property)
    obtain ⟨U,⟨ho,hp,hu⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis p.val).mem_iff.mp
      (wo.mem_nhds wp)
    have hf : HorizontalInCharts F U := fun t ht ↦ hF t (sub ht)
    have proj (t) (ht : t ∈ U) := hq t (sub ht)
    have step (u v : S) (hu' : u.val ∈ U) (eu : F u.val = a) (hv : v.val ∈ U)
        (ev : F v.val = a) (r : P u) : P v := by
      refine ⟨U,ho,hv,F,hf,proj,ev,fun g hg ↦ ?_⟩
      exact (ho.eventually_mem hv).mono fun _ ht ↦
        RigidBranchAt.eqOn r hm ho hu.isPreconnected hu' hf proj eu g hg ht
    filter_upwards [normalized_near hk ha p ho hp hf proj e] with z hz
    exact ⟨step p z hp e hz.1 hz.2,step z p hz.1 hz.2 hp e⟩
  obtain ⟨t,ht,hr⟩ := seed
  intro z hz
  exact PreconnectedSpace.induction₂' (fun u v ↦ P u → P v) near
    ⟨fun _ _ _ e d ↦ d ∘ e⟩ ⟨t,ht⟩ ⟨z,hz⟩ hr
end Propagation

/-- Single-valued continuation in an ambient neighbourhood of the whole fibre,
with prescribed value `a` on it. Only one point is tested for rigidity. -/
theorem continue_rigid [Smooth ρ] [T2Space (ρ.An s)] [LocallyConnectedSpace S]
    (hm : Translates Γ M) (h : Lifts Γ obs) (hk : IsCompact S) (hc : _root_.IsConnected S)
    (ha : ∀ t ∈ S, a ∈ obs t) (seed : ∃ t ∈ S, RigidBranchAt Γ obs t a) :
    ∃ U : Set (ρ.An s), IsOpen U ∧ S ⊆ U ∧ ∃ L : ρ.An s → Flag M,
      HorizontalInCharts L U ∧ (∀ t ∈ U, MulAction.orbit Γ (L t) = obs t) ∧
      ∀ t ∈ S, L t = a := by
  let := smooth_lpc ρ s
  have good := rigidBranchAt_fibre hm h hk hc ha seed
  choose R ro ri F hh hq he rig using fun p : S ↦ good p.val p.property
  -- Only one sheet per chosen chart is needed; these sheets agree as germs on S.
  let b (p : S) (_ : Unit) := F p
  let A (p : S) := sectionAt R b p () ⟨p.val,ri p⟩
  have cont : Continuous A := by
    refine continuous_def.mpr fun O hO ↦ isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
    have op := LiftGerm.open_iff.mp hO p ()
    have atP : p.val ∈ Subtype.val '' (sectionAt R b p () ⁻¹' O) := ⟨⟨_,ri p⟩,hp,rfl⟩
    filter_upwards [normalized_near hk ha p (ro p) (ri p) (hh p) (hq p) (he p),
      continuous_subtype_val.continuousAt.eventually
        (((ro p).isOpenMap_subtype_val _ op).eventually_mem atP)] with z hz hzo
    obtain ⟨⟨w,hw⟩,hwO,ez⟩ := hzo
    change w = z.val at ez
    subst w
    have eq := (normalized_eq hm (ro p) hw (hh p) (hq p) hz.2
      (ro z) (ri z) (hh z) (hq z) (he z) (rig z)).symm
    have same : A z = sectionAt R b p () ⟨z.val,hw⟩ :=
      sheet_inj p () ⟨hw,Germ.coe_eq.mpr eq⟩ ⟨hw,rfl⟩ rfl
    exact show A z ∈ O from same.symm ▸ (show sectionAt R b p () ⟨z.val,hw⟩ ∈ O from hwO)
  obtain ⟨U,hu,hs,t,ht,base,ext⟩ := extend_section (germ_local ro b) hk hc.nonempty
    (⟨A,cont⟩ : C(S, Point R b)) (fun _ ↦ rfl)
  let L (y : ρ.An s) := (t y).germ.value
  have rep (y) (hy : y ∈ U) : ∃ p : S, y ∈ R p ∧ L =ᶠ[𝓝 y] F p := by
    obtain ⟨p,u,hyp,hg⟩ := (t y).represented
    refine ⟨p,base y hy ▸ hyp,?_⟩
    have ht' := ht.continuousAt (hu.mem_nhds hy)
    have hy' : t y ∈ sheet R b p u := ⟨hyp,hg⟩
    filter_upwards [hu.eventually_mem hy,
      ht'.eventually ((sheet_open p u (ro p)).eventually_mem hy')] with z hz hzg
    exact (congrArg Germ.value hzg.2).trans (congrArg (F p) (base z hz))
  refine ⟨U,hu,hs,L,?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,hyp,hg⟩ := rep y hy
    obtain ⟨m,c,hc',hhor⟩ := hh p y hyp
    have ht' : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [c.left_inv hc'] using (c.symm_regAt (c.map_source hc')).continuousAt.tendsto
    exact ⟨m,c,hc',hhor.congr ((hg.symm.comp_tendsto ht').fun_comp Flag.fil)⟩
  · intro y hy
    obtain ⟨p,hyp,hg⟩ := rep y hy
    rw [hg.self_of_nhds]
    exact hq p y hyp
  · intro y hy
    exact (congrArg (fun w : Point R b ↦ w.germ.value) (ext ⟨y,hy⟩)).trans (he ⟨y,hy⟩)

/-- A lift on an open neighbourhood of the specified set, not just a lift
of the restriction to the set. -/
def ContinuesOn (Γ : Type) [Group Γ] [MulAction Γ (Flag M)]
    (obs : ρ.An s → Set (Flag M)) (S : Set (ρ.An s)) : Prop :=
  ∃ U : Set (ρ.An s), IsOpen U ∧ S ⊆ U ∧ ∃ L : ρ.An s → Flag M,
    HorizontalInCharts L U ∧ ∀ t ∈ U, MulAction.orbit Γ (L t) = obs t

/-- The original resolution need not have connected fibres. Components of a
compact locally connected fibre are compact and relatively open. -/
theorem continue_component [Smooth ρ] [T2Space (ρ.An s)] [LocallyConnectedSpace S]
    (hm : Translates Γ M) (h : Lifts Γ obs) (hk : IsCompact S) (hy : y ∈ S)
    (const : ∀ u ∈ S, ∀ v ∈ S, obs u = obs v)
    (seed : ∃ t ∈ connectedComponentIn S y, ∃ a, RigidBranchAt Γ obs t a) :
    ContinuesOn Γ obs (connectedComponentIn S y) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hk
  let p : S := ⟨y,hy⟩
  have cp : IsCompact (connectedComponentIn S y) := by
    rw [connectedComponentIn_eq_image hy]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have lc : LocallyConnectedSpace (connectedComponentIn S y) := by
    rw [connectedComponentIn_eq_image hy]
    let : LocallyConnectedSpace (connectedComponent p) :=
      isOpen_connectedComponent.locallyConnectedSpace
    let e := IsEmbedding.subtypeVal.homeomorphImage (connectedComponent p)
    exact e.symm.isOpenEmbedding.locallyConnectedSpace
  have con : _root_.IsConnected (connectedComponentIn S y) :=
    ⟨⟨y,mem_connectedComponentIn hy⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨t,ht,a,hr⟩ := seed
  have sub := connectedComponentIn_subset S y
  have mem (u) (hu : u ∈ connectedComponentIn S y) : a ∈ obs u := by
    rw [const u (sub hu) t (sub ht)]
    exact hr.mem
  obtain ⟨U,ho,hs,L,hh,hq,_⟩ := continue_rigid hm h cp con mem ⟨t,ht,hr⟩
  exact ⟨U,ho,hs,L,hh,hq⟩

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {period : π.An s → Set (Flag M)}

omit [Countable Γ] [FiniteDimensional ℂ V] in
/-- Pull a single branch back on a neighbourhood of the full comparison fibre. -/
theorem ContinuesOn.pull [Smooth ρ] (p : Y ⟶ X) (wp : p ≫ π = ρ) {T : Set (π.An s)}
    (h : ContinuesOn Γ period T) (sub : MapsTo (p.an wp) S T) :
    ContinuesOn Γ (period ∘ p.an wp) S := by
  obtain ⟨U,hu,hs,B,hh,he⟩ := h
  refine ⟨_,hu.preimage (p.continuous_an wp),fun _ ht ↦ hs (sub ht),B ∘ p.an wp,?_,
    fun _ ht ↦ he _ ht⟩
  intro z hz
  obtain ⟨d,hd⟩ := (ρ.smoothAt z.val.support).hasDim_an (x := z)
  let ψ := p.an (s := s) wp ∘ d.symm
  have hψ : HolAt ψ (d z) := (p.regAt_an wp _).comp (d.symm_regAt (d.map_source hd))
  have e : ψ (d z) = p.an wp z := congrArg (p.an wp) (d.left_inv hd)
  obtain ⟨_,c,hc,hor⟩ := hh (ψ (d z)) (by rw [e]; exact hz)
  refine ⟨_,d,hd,?_⟩
  apply (hor.comp (φ := c ∘ ψ) (z := d z) ((c.regAt hc).comp hψ).analyticAt).congr
  filter_upwards [hψ.continuousAt.eventually (c.eventually_left_inv hc)] with t ht
  exact congrArg (fun y ↦ (B y).fil) ht

variable {I : Scheme.{0}} {i : I ⟶ X} [IsOpenImmersion i] {u : I ⟶ Sp K}
    {P : Resolution.Model u} {r : P.Y ⟶ X}

/-- The actual comparison step needs only single-valued continuation near each
exceptional fibre. Countability and connectedness then give descent to the
smooth target, without any condition on stabilizers. -/
theorem transfer_of_continuation [CharZero K] [Smooth π] (hp : P.Resolves i π r)
    (hd : DenseRange i) (hm : Translates Γ M) (hl : Lifts Γ (period ∘ r.an hp.over))
    (ht : ∀ x ∉ locus i π s, ContinuesOn Γ (period ∘ r.an hp.over) (r.an hp.over ⁻¹' {x})) :
    Lifts Γ period := by
  have := hp.projective
  have := IsProjective.isProper r
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  have hc (x : π.An s) := connected_at_smooth hp hd x (π.smoothAt _)
  intro x
  have lifted : ContinuesOn Γ (period ∘ r.an hp.over) (r.an hp.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i π s
    · have := resolution_fibre_lpc r hp.over x
      exact continue_fibre hm hl ((r.isProperMap_an hp.over).isCompact_preimage isCompact_singleton)
        (hc x) (loops_on_open hp hd hx)
    exact ht x hx
  obtain ⟨T,ht',hs,L,hL,hq⟩ := lifted
  obtain ⟨U,ho,hx,hu⟩ := shrink_under_closed_map (r.isProperMap_an hp.over).isClosedMap ht' hs
  have cnt (z) (hz : z ∈ U) : (L '' (r.an hp.over ⁻¹' {z})).Countable := by
    apply (orbit_fibre Γ (period z)).mono
    rintro _ ⟨w,hw,rfl⟩
    change r.an hp.over w = z at hw
    subst z
    exact hq w (hu hz)
  obtain ⟨B,he,_,_,hor,_⟩ := exists_horizontal_descent hp.over ho
    (G := L) (fun z hz ↦ hL z (hu hz)) (fun z _ ↦ (hc z).isPreconnected) cnt
  refine ⟨U,ho,hx,B,?_,?_⟩
  · intro z hz
    obtain ⟨c,hc'⟩ := (π.smoothAt z.val.support).hasDim_an (x := z)
    exact ⟨_,c,hc',hor c.symm (c z) (c.symm_regAt (c.map_source hc')) (by rwa [c.left_inv hc'])⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := (r.mem_range_an hp.over z).mpr (r.surjective _)
    exact (congrArg (MulAction.orbit Γ) (he (show w ∈ r.an hp.over ⁻¹' U from hz))).trans
      (hq w (hu hz))

/-- Obstruction at the level of group actions, not a geometric counterexample
 to §6. The constant branch is globally single valued and fixed by its own
 stabilizer. But each point stabilizer moves a different member of the orbit. -/
theorem single_branch_not_fixedNear {T : Type} [TopologicalSpace T] (x : T) :
    let q := fun _ : T ↦ MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3)
    (∃ F : T → Fin 3, Continuous F ∧ (∀ t, MulAction.orbit (Equiv.Perm (Fin 3)) (F t) = q t) ∧
      ∀ g : Equiv.Perm (Fin 3), g • F x = F x → ∀ t, g • F t = F t) ∧
    ¬ ∃ a, FixedNear (Equiv.Perm (Fin 3)) q x a := by
  refine ⟨⟨fun _ ↦ 0,continuous_const,fun _ ↦ rfl,fun _ hg _ ↦ hg⟩,?_⟩
  rintro ⟨a,ha⟩
  have other : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ k ≠ j := by decide
  obtain ⟨j,k,hj,hk,ne⟩ := other a
  have fix : (Equiv.swap j k : Equiv.Perm (Fin 3)) • a = a :=
    Equiv.swap_apply_of_ne_of_ne hj hk
  have mem : j ∈ MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3) :=
    MulAction.mem_orbit_iff.mpr ⟨Equiv.swap 0 j,Equiv.swap_apply_left 0 j⟩
  exact ne ((Equiv.swap_apply_left j k).symm.trans
    ((ha.2 (Equiv.swap j k) fix).self_of_nhds j mem))

#print axioms continue_rigid
#print axioms single_branch_not_fixedNear
end Positive.TheoremSix.Prescribed

namespace Positive.TheoremSix.Isolated
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

/-- Test one germ per connected component of an exceptional fibre on the
*given* model. No choice of comparison is involved. -/
def RigidOff (hr : L.Resolves i J.reduced.obj.π r) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
  letI := D.flagAction b Γ hΓ
  ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), ∀ y ∈ r.an hr.over ⁻¹' {x},
    ∃ z ∈ connectedComponentIn (r.an hr.over ⁻¹' {x}) y, ∃ a,
      Prescribed.RigidBranchAt Γ (fun t ↦ Subtype.val '' period (J.objPoints (r.an hr.over t))) z a

/-- Alternatively one can supply actual continuation near each such component,
without *any* assertion about stabilizers of values or germs. -/
def ContinuesOff (hr : L.Resolves i J.reduced.obj.π r) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
  letI := D.flagAction b Γ hΓ
  ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)), ∀ y ∈ r.an hr.over ⁻¹' {x},
    Prescribed.ContinuesOn Γ (fun t ↦ Subtype.val '' period (J.objPoints (r.an hr.over t)))
      (connectedComponentIn (r.an hr.over ⁻¹' {x}) y)

variable {hr : L.Resolves i J.reduced.obj.π r}

/-- The earlier `StableOff` is sufficient, with no further geometric input. -/
theorem StableOff.rigidOff (hs : StableOff J i hΓ period)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    RigidOff hr hΓ period := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  intro x hx y hy
  obtain ⟨a,ha⟩ := hs x hx
  refine ⟨y,mem_connectedComponentIn hy,a.val,?_⟩
  have fix := Pure.fixed_flags hΓ (ha.pull (r.continuous_an hr.over).continuousAt
    (show r.an hr.over y = x from hy))
  exact Prescribed.FixedNear.rigidBranchAt fix hm hl.flags

/-- Propagate and extend on the original resolution, before comparing models. -/
theorem RigidOff.continuesOff [Countable Γ] (hs : RigidOff hr hΓ period)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have := hr.projective
  have := IsProjective.isProper r
  have := IsQuasiProjective.isSeparated L.π
  intro x hx y hy
  have := resolution_fibre_lpc r hr.over x
  have hk := (r.isProperMap_an hr.over).isCompact_preimage (isCompact_singleton (x := x))
  refine Prescribed.continue_component hm hl.flags hk hy ?_ (hs x hx y hy)
  intro u hu v hv
  exact congrArg (fun z ↦ Subtype.val '' period (J.objPoints z))
    ((show r.an hr.over u = x from hu).trans (show r.an hr.over v = x from hv).symm)

namespace Comparison
variable (C : Comparison J hr)

/-- A connected right fibre maps into a single component of a left-side
exceptional fibre. In particular we do not need connected fibres over the
possibly nonnormal original atlas, or continuation on its singular base. -/
theorem transfer_flags_of_continuation [Countable Γ]
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) :
    letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' period (J.objPoints (C.p.an C.hp.over y))) := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  refine Prescribed.transfer_of_continuation C.right C.dense hm (C.pure_common hl).flags ?_
  intro x hx
  rw [C.open_eq] at hx
  let F := C.b.an C.right.over ⁻¹' {x}
  let S := r.an hr.over ⁻¹' {C.p.an C.hp.over x}
  have sub : C.a.an C.left.over '' F ⊆ S := by
    rintro _ ⟨w,hw,rfl⟩
    exact (congrFun C.square w).trans (congrArg (C.p.an C.hp.over)
      (show C.b.an C.right.over w = x from hw))
  have hc := (C.right_fibre x).2.1.image _ (C.a.continuous_an C.left.over).continuousOn
  obtain ⟨y,hy⟩ := hc.nonempty
  have incl := hc.isPreconnected.subset_connectedComponentIn hy sub
  let q := fun z ↦ Subtype.val '' period (J.objPoints z)
  change Prescribed.ContinuesOn Γ ((q ∘ C.p.an C.hp.over) ∘ C.b.an C.right.over) F
  rw [Function.comp_assoc, ← C.square, ← Function.comp_assoc]
  exact Prescribed.ContinuesOn.pull C.a C.left.over (hs _ hx y (sub hy))
    (fun _ hw ↦ incl (mem_image_of_mem _ hw))

/-- The entire modified node, not just its rank open, inherits the lifts. -/
theorem part_flags_of_continuation [Countable Γ] {f : I.obj ⟶ J.obj} (A : Part I J f C.hp)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) :
    letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' period (A.toAtlas y)) := by
  let := D.flagAction b Γ hΓ
  rw [A.toAtlas_eq]
  exact Prescribed.Lifts.pull A.b A.overBase (C.transfer_flags_of_continuation hl hs)
end Comparison

/-- The conclusion of `isolated_nodes_global` under componentwise continuation.
`RigidOff.continuesOff` supplies this from one normalized germ per component. -/
theorem isolated_nodes_global_of_continuation [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) C.hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧ E.Global D b Γ hΓ period := by
  obtain ⟨C,nodes⟩ := isolated_nodes hr hi dim hf ha hl
  refine ⟨C,?_⟩
  intro B I _ f _ l hu hv
  obtain ⟨S,hzero,A,E,sat,fin,rank,pos,matched⟩ := nodes I f l hu hv
  obtain ⟨us,ut⟩ := S.restrict_squares f l hu hv
  exact ⟨S,hzero,A,E,sat,fin,rank,pos,matched,
    E.global_of_flags _ us ut ha (C.part_flags_of_continuation A hl hs)⟩

#print axioms StableOff.rigidOff
#print axioms RigidOff.continuesOff
#print axioms isolated_nodes_global_of_continuation
end Positive.TheoremSix.Isolated
end
