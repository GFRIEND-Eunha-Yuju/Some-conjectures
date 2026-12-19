import IsolatedNodeReduction

/-!
# §6: resolving composable arrows without assuming a composition on the resolution

Take the closure of the graph of the three canonical lifts (two arrows and
*their given composite*) over the simultaneous isomorphism locus. Properness
makes this refinement onto, including over the exceptional locus. Equality of
endpoints then extends from a dense set. This is a refinement of the second
nerve space, not an assertion that an arbitrary resolution is functorial.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.PathGeneration Positive.TransportAdapter Positive.Active
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated

namespace ArrowGraph

section Graph
variable {Z Y T : Type} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T]
    (r : Z → Y) (d : T → Y) (G : Set Z)

/-- Only the closure of the good graph, not the entire fibre product. -/
abbrev Space := ↥(closure {w : Z × T | w.1 ∈ G ∧ d w.2 = r w.1})

variable {r d G}

omit [TopologicalSpace Y] in
theorem dense : Dense ((fun w : Space r d G ↦ w.val.1) ⁻¹' G) := by
  intro w
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  rw [mem_preimage]
  refine closure_mono ?_ w.property
  exact fun z hz ↦ ⟨⟨z,subset_closure hz⟩,hz.1,rfl⟩

variable [T2Space Y]

theorem comm (cr : Continuous r) (cd : Continuous d) (w : Space r d G) :
    d w.val.2 = r w.val.1 := by
  exact closure_minimal (fun _ h ↦ h.2)
    (isClosed_eq (cd.comp continuous_snd) (cr.comp continuous_fst)) w.property

theorem projection (cr : Continuous r) (pd : IsProperMap d) (sd : Function.Surjective d)
    (dg : Dense G) {U : Set Y} (id' : InjOn d (d ⁻¹' U)) (rg : MapsTo r G U) :
    let p := fun w : Space r d G ↦ w.val.1
    IsProperMap p ∧ Function.Surjective p ∧ InjOn p (p ⁻¹' G) ∧ Dense (p ⁻¹' G) := by
  intro p
  have eq := comm (G := G) cr pd.continuous
  have pp : IsProperMap p := by
    let g := fun z ↦ (z,r z)
    have em : g ∘ p = fun w : Space r d G ↦ Prod.map id d w.val :=
      funext fun w ↦ Prod.ext rfl (eq w).symm
    apply isProperMap_of_comp_of_inj (g := g) continuous_subtype_val.fst
      (continuous_id.prodMk cr) _ (fun _ _ e ↦ congrArg Prod.fst e)
    rw [em]
    exact (isProperMap_id.prodMap pd).restrict isClosed_closure
  refine ⟨pp,?_,?_,dense⟩
  · have sub : G ⊆ range p := by
      intro z hz
      obtain ⟨t,ht⟩ := sd (r z)
      exact ⟨⟨(z,t),subset_closure ⟨hz,ht⟩⟩,rfl⟩
    exact fun z ↦ closure_minimal sub pp.isClosedMap.isClosed_range (dg z)
  · intro x hx y hy h
    have good (z : Space r d G) (hz : p z ∈ G) : z.val.2 ∈ d ⁻¹' U := by
      rw [mem_preimage,eq]
      exact rg hz
    exact Subtype.ext (Prod.ext h (id' (good x hx) (good y hy)
      ((eq x).trans ((congrArg r h).trans (eq y).symm))))
end Graph

section Pairs
variable {X R S : Type} [TopologicalSpace X] [TopologicalSpace R] [TopologicalSpace S]

/-- Étale base change, in the only topological form needed for pairs. -/
theorem open_fst {t : R → X} {s : S → X} (ct : Continuous t) (os : IsOpenMap s) :
    IsOpenMap (fun p : {p : R × S // t p.1 = s p.2} ↦ p.val.1) := by
  apply isOpenMap_iff_nhds_le.mpr
  rintro ⟨⟨x,y⟩,h⟩ V hV
  rw [mem_map,nhds_subtype_eq_comap,mem_comap] at hV
  obtain ⟨U,hU,hu⟩ := hV
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp hU
  have he : s '' B ∈ 𝓝 (t x) := by
    change t x = s y at h
    rw [h]
    exact os.image_mem_nhds hB
  apply mem_of_superset (inter_mem hA (ct.continuousAt.preimage_mem_nhds he))
  rintro z ⟨ha,w,hb,hw⟩
  exact hu (a := ⟨(z,w),hw.symm⟩) (hab ⟨ha,hb⟩)

theorem open_snd {t : R → X} {s : S → X} (ot : IsOpenMap t) (cs : Continuous s) :
    IsOpenMap (fun p : {p : R × S // t p.1 = s p.2} ↦ p.val.2) := by
  let e : {p : R × S // t p.1 = s p.2} ≃ₜ {p : S × R // s p.1 = t p.2} :=
    { toFun := fun p ↦ ⟨p.val.swap,p.property.symm⟩
      invFun := fun p ↦ ⟨p.val.swap,p.property.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _ }
  exact (open_fst cs ot).comp e.isOpenMap

/-- The genuine analytic endpoint square is weakly cartesian: any choice
on the modified base can be respected. Properness and density replace an
assumption about lifts of individual exceptional points. -/
theorem fill {T : Type} [TopologicalSpace T] [T2Space S] [T2Space R]
    {p : T → R} {s : R → X} {q : S → X} {k : T → S} {V : Set X}
    (pp : IsProperMap p) (sp : Function.Surjective p) (os : IsOpenMap s)
    (cq : Continuous q) (iq : InjOn q (q ⁻¹' V)) (dq : Dense (q ⁻¹' V))
    (ck : Continuous k) (comm : ∀ z, q (k z) = s (p z))
    (x : S) (r : R) (h : q x = s r) : ∃ z, k z = x ∧ p z = r := by
  let D := {w : S × R // q w.1 = s w.2}
  let j : T → S × R := fun z ↦ (k z,p z)
  have pj : IsProperMap j := isProperMap_of_comp_of_t2 (g := Prod.snd)
    (ck.prodMk pp.continuous) continuous_snd pp
  have cl : IsClosed ((fun w : D ↦ w.val) ⁻¹' range j) :=
    pj.isClosedMap.isClosed_range.preimage continuous_subtype_val
  have sub : (fun w : D ↦ w.val.1) ⁻¹' (q ⁻¹' V) ⊆ (fun w : D ↦ w.val) ⁻¹' range j := by
    intro w hw
    obtain ⟨z,hz⟩ := sp w.val.2
    have e : q (k z) = q w.val.1 := (comm z).trans ((congrArg s hz).trans w.property.symm)
    exact ⟨z,Prod.ext (iq (by rw [mem_preimage,e]; exact hw) hw e) hz⟩
  obtain ⟨z,hz⟩ := closure_minimal sub cl ((dq.preimage (open_fst cq os)) ⟨(x,r),h⟩)
  exact ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩
end Pairs
end ArrowGraph

namespace Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)

abbrev down : E.T.π.An s₀ → I.arr.ratPt := E.d.an E.resolves.over
abbrev srcUp : E.T.π.An s₀ → A.N.π.An s₀ := E.u.an E.wu
abbrev tgtUp : E.T.π.An s₀ → A.N.π.An s₀ := E.v.an E.wv

abbrev regularObj (A : Part I J f hp) := locus A.U.ι I.obj.π s₀
abbrev regularArr (A : Part I J f hp) := locus A.arrowOpen.ι (B.s ≫ I.obj.π) s₀

theorem regular_iff (A : Part I J f hp) (r : I.arr.ratPt) :
    r ∈ regularArr A ↔ I.source r ∈ regularObj A ∧ I.target r ∈ regularObj A := by
  change r.val.support ∈ range A.arrowOpen.ι ↔ (B.s.pt r.val).support ∈ range A.U.ι ∧
    (B.t.pt r.val).support ∈ range A.U.ι
  rw [A.arrowOpen.range_ι, A.U.range_ι, Scheme.pt.support_pt, Scheme.pt.support_pt]
  rfl

theorem down_resolution : IsOpen (regularArr A) ∧ Dense (regularArr A) ∧
    IsProperMap E.down ∧ Function.Surjective E.down ∧
    InjOn E.down (E.down ⁻¹' regularArr A) ∧ Dense (E.down ⁻¹' regularArr A) := by
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  exact analytic_resolution E.resolves s₀ E.dense

/-- A point of the second nerve is regular if both of its edges are. -/
abbrev regularPair (A : Part I J f hp) :=
  {z : Pairs I.source I.target | z.val.1 ∈ regularArr A ∧ z.val.2 ∈ regularArr A}

include E in
theorem pair_open_dense : IsOpen (regularPair A) ∧ Dense (regularPair A) := by
  obtain ⟨op,dn,_⟩ := E.down_resolution
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  have o₁ := ArrowGraph.open_fst tv.continuous su.isOpenMap
  have o₂ := ArrowGraph.open_snd tv.isOpenMap su.continuous
  have c : Continuous (fun z : Pairs I.source I.target ↦ z.val) := continuous_subtype_val
  have h₁ := op.preimage c.fst
  have h₂ := op.preimage c.snd
  exact ⟨h₁.inter h₂,(dn.preimage o₁).inter_of_isOpen_right (dn.preimage o₂) h₂⟩

abbrev three (I : ComplexAtlas B) (z : Pairs I.source I.target) :=
  (z.val.1,z.val.2,I.composition.mul z)

abbrev downThree := Prod.map E.down (Prod.map E.down E.down)

/-- The proper common refinement for composable arrows. -/
abbrev Nerve₂ := ArrowGraph.Space (three I) E.downThree (regularPair A)

abbrev forget₂ (x : E.Nerve₂) : Pairs I.source I.target := x.val.1
abbrev first (x : E.Nerve₂) : E.T.π.An s₀ := x.val.2.1
abbrev second (x : E.Nerve₂) : E.T.π.An s₀ := x.val.2.2.1
abbrev composite (x : E.Nerve₂) : E.T.π.An s₀ := x.val.2.2.2

theorem continuous_three (I : ComplexAtlas B) : Continuous (three I) :=
  continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.prodMk I.composition.cont)

private theorem hausdorff (I : ComplexAtlas B) : T2Space I.arr.ratPt := by
  have : IsSFT I.arr.π := I.arrFT
  exact Scheme.Hom.t2Space_an I.arr.π s₀

theorem lift_eq (x : E.Nerve₂) :
    E.down (E.first x) = (E.forget₂ x).val.1 ∧ E.down (E.second x) = (E.forget₂ x).val.2 ∧
    E.down (E.composite x) = I.composition.mul (E.forget₂ x) := by
  have := hausdorff I
  have h := E.down_resolution.2.2.1.continuous
  have e := ArrowGraph.comm (continuous_three I) (h.prodMap (h.prodMap h)) x
  exact ⟨congrArg Prod.fst e,congrArg (fun z ↦ z.2.1) e,congrArg (fun z ↦ z.2.2) e⟩

/-- Proper and onto *all* composable pairs, without any chosen lifts. -/
theorem refinement : IsProperMap E.forget₂ ∧ Function.Surjective E.forget₂ ∧
    InjOn E.forget₂ (E.forget₂ ⁻¹' regularPair A) ∧ Dense (E.forget₂ ⁻¹' regularPair A) := by
  have := hausdorff I
  obtain ⟨_,_,pd,sd,id',_⟩ := E.down_resolution
  refine ArrowGraph.projection (U := regularArr A ×ˢ regularArr A ×ˢ regularArr A)
    (continuous_three I) (pd.prodMap (pd.prodMap pd)) (sd.prodMap (sd.prodMap sd))
    E.pair_open_dense.2 (id'.prodMap (id'.prodMap id')) ?_
  intro z hz
  refine ⟨hz.1,hz.2,(regular_iff A _).mpr ?_⟩
  rw [I.composition.src,I.composition.tgt]
  exact ⟨((regular_iff A _).mp hz.1).1,((regular_iff A _).mp hz.2).2⟩

theorem srcUp_eq (x : E.T.π.An s₀) :
    A.q.an A.resolves.over (E.srcUp x) = I.source (E.down x) := E.source_eq x

theorem tgtUp_eq (x : E.T.π.An s₀) :
    A.q.an A.resolves.over (E.tgtUp x) = I.target (E.down x) := E.target_eq x

private theorem extend_eq {g h : E.Nerve₂ → A.N.π.An s₀} (cg : Continuous g)
    (ch : Continuous h) (eq : ∀ z, E.forget₂ z ∈ regularPair A →
      A.q.an A.resolves.over (g z) ∈ regularObj A ∧
      A.q.an A.resolves.over (g z) = A.q.an A.resolves.over (h z)) : g = h := by
  have := IsQuasiProjective.isSeparated A.N.π
  obtain ⟨_,_,_,_,inj,_⟩ := analytic_resolution A.resolves s₀ A.dense
  have good : EqOn g h (E.forget₂ ⁻¹' regularPair A) := by
    intro z hz
    obtain ⟨hm,he⟩ := eq z hz
    exact inj hm (by rw [mem_preimage,← he]; exact hm) he
  exact funext fun z ↦ good.closure cg ch (E.refinement.2.2.2 z)

theorem cont_srcUp : Continuous E.srcUp := E.u.continuous_an E.wu
theorem cont_tgtUp : Continuous E.tgtUp := E.v.continuous_an E.wv
theorem cont_first : Continuous E.first := continuous_subtype_val.snd.fst
theorem cont_second : Continuous E.second := continuous_subtype_val.snd.snd.fst
theorem cont_composite : Continuous E.composite := continuous_subtype_val.snd.snd.snd

/-- The two lifted arrows meet at the very same point of the modification,
not merely at points in the same exceptional fibre. -/
theorem middle : E.tgtUp ∘ E.first = E.srcUp ∘ E.second := by
  apply E.extend_eq (E.cont_tgtUp.comp E.cont_first) (E.cont_srcUp.comp E.cont_second)
  intro z hz
  simp only [Function.comp_apply,E.tgtUp_eq,E.srcUp_eq,(E.lift_eq z).1,(E.lift_eq z).2.1]
  exact ⟨((regular_iff A _).mp hz.1).2,(E.forget₂ z).property⟩

theorem start : E.srcUp ∘ E.first = E.srcUp ∘ E.composite := by
  apply E.extend_eq (E.cont_srcUp.comp E.cont_first) (E.cont_srcUp.comp E.cont_composite)
  intro z hz
  simp only [Function.comp_apply,E.srcUp_eq,(E.lift_eq z).1,(E.lift_eq z).2.2]
  exact ⟨((regular_iff A _).mp hz.1).1,(I.composition.src _).symm⟩

theorem finish : E.tgtUp ∘ E.second = E.tgtUp ∘ E.composite := by
  apply E.extend_eq (E.cont_tgtUp.comp E.cont_second) (E.cont_tgtUp.comp E.cont_composite)
  intro z hz
  simp only [Function.comp_apply,E.tgtUp_eq,(E.lift_eq z).2.1,(E.lift_eq z).2.2]
  exact ⟨((regular_iff A _).mp hz.2).2,(I.composition.tgt _).symm⟩

/-- The missing germ detection hypothesis on the actual second nerve. -/
theorem composite_images : NodeCharts.HasOpenImagePart (E.tgtUp ∘ E.composite) := by
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  obtain ⟨ov,dv,cq,sq,iq,_⟩ := analytic_resolution A.resolves s₀ A.dense
  obtain ⟨pd,sd,id',dd⟩ := E.refinement
  refine NodeCharts.image_part_of_square pd sd E.pair_open_dense.1 id' dd cq.continuous
    sq ov dv iq (tv.isOpenMap.comp (ArrowGraph.open_snd tv.isOpenMap su.continuous)) ?_
  intro z
  simp only [Function.comp_apply,E.tgtUp_eq,(E.lift_eq z).2.2]
  exact I.composition.tgt _

section Germs
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading NodeCharts
open scoped TensorProduct
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {obs : A.N.π.An s₀ → Set (D.Domain b)}
    {H : ∀ x, Representative D b Γ hΓ obs x}
    {e : Along H E.srcUp ≃ₜ Along H E.tgtUp}

/-- No putative lifted composition, no extra endpoint equations and no
openness assumption on the exceptional locus are inputs to this cocycle. -/
theorem cocycle (he : ∀ p, Related H p (e p)) :
    reindex he E.second rfl E.finish ∘ reindex he E.first E.start E.middle =
      reindex he E.composite rfl rfl :=
  reindex_cocycle he E.cont_srcUp E.cont_tgtUp E.cont_first E.cont_second
    E.cont_composite E.middle E.start E.finish E.composite_images
end Germs

/-- Over each original arrow its source can be prescribed arbitrarily,
even on the exceptional set. No smoothness condition on the endpoints. -/
theorem lift_source (x : A.N.π.An s₀) (r : I.arr.ratPt)
    (h : A.q.an A.resolves.over x = I.source r) :
    ∃ z, E.srcUp z = x ∧ E.down z = r := by
  have := hausdorff I
  have := IsQuasiProjective.isSeparated A.N.π
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  obtain ⟨_,_,cq,_,iq,dq⟩ := analytic_resolution A.resolves s₀ A.dense
  obtain ⟨_,_,pd,sd,_⟩ := E.down_resolution
  exact ArrowGraph.fill pd sd su.isOpenMap cq.continuous iq dq E.cont_srcUp E.srcUp_eq x r h

theorem lift_target (x : A.N.π.An s₀) (r : I.arr.ratPt)
    (h : A.q.an A.resolves.over x = I.target r) :
    ∃ z, E.tgtUp z = x ∧ E.down z = r := by
  have := hausdorff I
  have := IsQuasiProjective.isSeparated A.N.π
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  obtain ⟨_,_,cq,_,iq,dq⟩ := analytic_resolution A.resolves s₀ A.dense
  obtain ⟨_,_,pd,sd,_⟩ := E.down_resolution
  exact ArrowGraph.fill pd sd tv.isOpenMap cq.continuous iq dq E.cont_tgtUp E.tgtUp_eq x r h

/-- Not only does the fibre over a given pair contain *some* triple; one
can prescribe any resolved first arrow (or dually any second arrow). -/
theorem prescribe_first (x : E.T.π.An s₀) (r : Pairs I.source I.target)
    (h : E.down x = r.val.1) : ∃ z, E.first z = x ∧ E.forget₂ z = r := by
  have := hausdorff I
  have := IsQuasiProjective.isSeparated E.T.π
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  obtain ⟨_,_,pd,_,id',dd⟩ := E.down_resolution
  obtain ⟨pp,sp,_⟩ := E.refinement
  exact ArrowGraph.fill pp sp (ArrowGraph.open_fst tv.continuous su.isOpenMap) pd.continuous
    id' dd E.cont_first (fun z ↦ (E.lift_eq z).1) x r h

theorem prescribe_second (x : E.T.π.An s₀) (r : Pairs I.source I.target)
    (h : E.down x = r.val.2) : ∃ z, E.second z = x ∧ E.forget₂ z = r := by
  have := hausdorff I
  have := IsQuasiProjective.isSeparated E.T.π
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  obtain ⟨_,_,pd,_,id',dd⟩ := E.down_resolution
  obtain ⟨pp,sp,_⟩ := E.refinement
  exact ArrowGraph.fill pp sp (ArrowGraph.open_snd tv.isOpenMap su.continuous) pd.continuous
    id' dd E.cont_second (fun z ↦ (E.lift_eq z).2.1) x r h

/-- Above the genuine unit section, the two endpoints agree even as germs
of maps. This forces the transport over *every* resolved unit to be trivial. -/
theorem unit_germ {z : E.T.π.An s₀} (hz : E.down z ∈ range I.identityPt) :
    E.srcUp =ᶠ[𝓝 z] E.tgtUp := by
  have := IsQuasiProjective.isSeparated A.N.π
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have idOpen : IsLocalHomeomorph I.identityPt := by
    apply IsLocalHomeomorph.of_comp (g := I.source) _ su (I.unit.continuous_pt s₀)
    rw [show I.source ∘ I.identityPt = id from funext I.es]
    exact (Homeomorph.refl _).isLocalHomeomorph
  obtain ⟨_,_,pd,_,_,dd⟩ := E.down_resolution
  obtain ⟨_,_,_,_,iq,_⟩ := analytic_resolution A.resolves s₀ A.dense
  let U := E.down ⁻¹' range I.identityPt
  have op : IsOpen U := idOpen.isOpenMap.isOpen_range.preimage pd.continuous
  have eq : EqOn E.srcUp E.tgtUp (U ∩ E.down ⁻¹' regularArr A) := by
    intro y hy
    obtain ⟨x,hx⟩ := hy.1
    have hv := (regular_iff A _).mp hy.2
    refine iq (by rw [mem_preimage,E.srcUp_eq]; exact hv.1)
      (by rw [mem_preimage,E.tgtUp_eq]; exact hv.2) ?_
    rw [E.srcUp_eq,E.tgtUp_eq,← hx,I.es,I.et]
  exact (op.eventually_mem hz).mono fun y hy ↦
    eq.closure E.cont_srcUp E.cont_tgtUp (op.inter_closure ⟨hy,dd y⟩)

theorem unit_exists (x : A.N.π.An s₀) :
    ∃ z, E.srcUp z = x ∧ E.tgtUp z = x ∧ E.down z = I.identityPt (A.q.an A.resolves.over x) := by
  obtain ⟨z,hz,hd⟩ := E.lift_source x _ (I.es _).symm
  exact ⟨z,hz,(E.unit_germ ⟨_,hd.symm⟩).eq_of_nhds.symm.trans hz,hd⟩

/-- In the presence of the original groupoid laws, every resolved arrow
has a reverse in the refinement, with a composite over a genuine unit. -/
theorem reverse_exists [GroupoidLaws B] (x : E.T.π.An s₀) :
    ∃ z, E.first z = x ∧ E.down (E.second z) = I.inversePt (E.down x) ∧
      E.srcUp (E.second z) = E.tgtUp x ∧ E.tgtUp (E.second z) = E.srcUp x ∧
      E.down (E.composite z) = I.identityPt (I.source (E.down x)) := by
  let r := E.down x
  let w : Pairs I.source I.target := ⟨(r,I.inversePt r),(I.rs _).symm⟩
  have ec : I.composition.mul w = I.identityPt (I.source r) := by
    apply Subtype.ext
    apply Scheme.pt.ext
    exact (GroupoidLaws.inverse (D := B) r.val.hom).trans (Category.assoc ..).symm
  obtain ⟨z,hx,hw⟩ := E.prescribe_first x w rfl
  obtain ⟨_,h₂,h₃⟩ := E.lift_eq z
  rw [hw] at h₂ h₃
  have he := h₃.trans ec
  have hq := (E.unit_germ (z := E.composite z) ⟨_,he.symm⟩).eq_of_nhds
  refine ⟨z,hx,h₂,?_,?_,he⟩
  · exact (congrFun E.middle z).symm.trans (congrArg E.tgtUp hx)
  · exact (congrFun E.finish z).trans (hq.symm.trans
      ((congrFun E.start z).symm.trans (congrArg E.srcUp hx)))

section Global
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading NodeCharts
open Q478.Res.LiftGerm
open scoped TensorProduct
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {obs : A.N.π.An s₀ → Set (D.Domain b)}
    {H : ∀ x, Representative D b Γ hΓ obs x}
    {e : Along H E.srcUp ≃ₜ Along H E.tgtUp}

/-- Units act on the actual germ covering by the identity, with no choice
of translates. This also applies to units above exceptional centres. -/
theorem transport_unit (he : ∀ p, Related H p (e p)) (x : Along H E.srcUp)
    (hx : E.down x.val.1 ∈ range I.identityPt) : (e x).val.2 = x.val.2 := by
  have eq := E.unit_germ hx
  let y : Along H E.tgtUp := ⟨x.val,x.property.trans eq.eq_of_nhds⟩
  obtain ⟨i,a,hi,ha⟩ := x.val.2.represented
  have hy : Related H x y := ⟨rfl,i,a,i,a,⟨hi,ha⟩,⟨hi,ha⟩,eq.fun_comp (branch H i a)⟩
  exact congrArg (fun w ↦ w.val.2)
    ((he x).unique E.cont_srcUp E.cont_tgtUp E.endpoint_images.2 hy)

/-- Apply directly to the `Global` witness from `isolated_nodes_global_of_modification`.
The same covering and the same unique comparison now have a unit law and a
cocycle on a proper, surjective refinement of the actual composable pairs. -/
theorem global_cocycle {period : J.obj.ratPt → Set (D.Domain b)}
    (h : E.Global D b Γ hΓ period) :
    ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x,
      let π := (Point.base : Point (patch H) (branch H) → A.N.π.An s₀)
      IsCoveringMap π ∧ Function.Surjective π ∧ E.Transitions H ∧
      IsProperMap E.forget₂ ∧ Function.Surjective E.forget₂ ∧
      ∃ e : Along H E.srcUp ≃ₜ Along H E.tgtUp,
        ∃ he : ∀ x, Related H x (e x),
          (∀ e' : Along H E.srcUp ≃ₜ Along H E.tgtUp, (∀ x, Related H x (e' x)) → e' = e) ∧
          (∀ x, E.down x.val.1 ∈ range I.identityPt → (e x).val.2 = x.val.2) ∧
          reindex he E.second rfl E.finish ∘ reindex he E.first E.start E.middle =
            reindex he E.composite rfl rfl := by
  obtain ⟨H,hc,hs,tr,e,he,hu⟩ := h
  exact ⟨H,hc,hs,tr,E.refinement.1,E.refinement.2.1,e,he,hu,E.transport_unit he,E.cocycle he⟩
end Global
end Part.Arrows
end Positive.TheoremSix.Isolated
end
