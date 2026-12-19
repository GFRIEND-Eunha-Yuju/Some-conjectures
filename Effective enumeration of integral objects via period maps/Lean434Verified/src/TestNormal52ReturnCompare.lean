import TestNormal52ReturnGerm
import TestComponent52Positive

/-! # Comparison over the original open

On the pullback of the germ covering, evaluate a local representative at
`t`. The same local lifts parametrize open charts on both pullbacks. Their
overlap relations coincide by uniqueness of lifts on connected inverse
images. This also proves continuity in both directions, without choosing
a global labelling of the fibres. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace Set Filter Topology
open OAI.NumberTheory.Transcendence.Curves
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6000
namespace Positive.TheoremSix.Isolated.Normal52.Return
section Topological
variable {N T O A : Type} [TopologicalSpace N] [TopologicalSpace T]
  [TopologicalSpace O] [TopologicalSpace A]

private abbrev Over (f : T → O) (p : A → O) := {z : T × A // f z.1 = p z.2}

omit [TopologicalSpace O] in
/-- A local section of the pullback is an open chart, even if the map to
its base is not injective. -/
private theorem chart_open {f : T → O} {p : A → O} (hp : IsLocallyInjective p)
    {D : Set T} (hd : IsOpen D) {s : ↥D → A} (hs : Continuous s)
    (e : ∀ t : ↥D, f t.val = p (s t)) :
    IsOpenEmbedding (fun t : ↥D ↦ (⟨(t.val,s t),e t⟩ : Over f p)) := by
  let a (z : Over f p) := z.val.1
  let b (z : Over f p) := z.val.2
  have ha : Continuous a := continuous_fst.comp continuous_subtype_val
  have hb : Continuous b := continuous_snd.comp continuous_subtype_val
  let W := a ⁻¹' D
  let r (z : ↥W) : ↥D := ⟨a z.val,z.property⟩
  have hr : Continuous r := (ha.comp continuous_subtype_val).subtype_mk _
  have ho := hp.isOpen_eqLocus (hs.comp hr) (hb.comp continuous_subtype_val)
    (funext fun z ↦ (e (r z)).symm.trans z.val.property)
  refine .of_continuous_injective_isOpenMap ((continuous_subtype_val.prodMk hs).subtype_mk _)
    (fun _ _ h ↦ Subtype.ext (congrArg a h)) ?_
  intro U hU
  have H := (hd.preimage ha).isOpenMap_subtype_val _ (ho.inter (hU.preimage hr))
  convert H using 1
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨⟨(t.val,s t),e t⟩,t.property⟩,⟨rfl,ht⟩,rfl⟩
  · rintro ⟨w,⟨hw,hu⟩,rfl⟩
    exact ⟨r w,hu,Subtype.ext (Prod.ext rfl hw)⟩

variable {j : T → N} {g : T → O} {q : A → O} {U V : Opens N}

private abbrev proj (j : T → N) (g : T → O) (q : A → O) :=
  TopCat.Presheaf.EtaleSpace.base (F := lifts j g q)

private def asGerm (s : Lifts j g q U) (t : ↥(j ⁻¹' (U : Set N))) : Over j (proj j g q) :=
  ⟨(t.val,⟨j t.val,(lifts j g q).germ U (j t.val) t.property s⟩),rfl⟩

private def asValue (s : Lifts j g q U) (t : ↥(j ⁻¹' (U : Set N))) : Over g q :=
  ⟨(t.val,s.val t),(s.property t).symm⟩

omit [TopologicalSpace O] in
private theorem germ_chart (hj : Continuous j) (hp : IsCoveringMap (proj j g q))
    (s : Lifts j g q U) : IsOpenEmbedding (asGerm s) := by
  let F := lifts j g q
  let a (t : ↥(j ⁻¹' (U : Set N))) : F.EtaleSpace := ⟨j t.val,F.germ U (j t.val) t.property s⟩
  have ha : Continuous a := by
    simp only [continuous_iff_continuousAt, ContinuousAt, nhds_generateFrom, tendsto_iInf,
      mem_ofPred_eq, tendsto_principal]
    rintro t _ ⟨hmem,V,r,rfl⟩
    obtain ⟨hv,he⟩ := hmem
    obtain ⟨W,hw,i,k,eq⟩ := F.germ_eq (j t.val) t.property hv s r he
    filter_upwards [(W.isOpen.preimage (hj.comp continuous_subtype_val)).mem_nhds hw] with y hy
    exact ⟨k.le hy,F.germ_ext W hy i k eq⟩
  exact chart_open hp.isLocalHomeomorph.isLocallyInjective (U.isOpen.preimage hj) ha (fun _ ↦ rfl)

private theorem value_chart (hj : Continuous j) (hq : IsCoveringMap q)
    (s : Lifts j g q U) : IsOpenEmbedding (asValue s) :=
  chart_open hq.isLocalHomeomorph.isLocallyInjective (U.isOpen.preimage hj) s.val.continuous
    (fun t ↦ (s.property t).symm)

/-- Two local representatives give the same germ precisely when they
label the same point in the original pullback. -/
private theorem overlap (hb : Basis j) (hq : IsCoveringMap q) (s : Lifts j g q U)
    (r : Lifts j g q V) (t : ↥(j ⁻¹' (U : Set N))) (u : ↥(j ⁻¹' (V : Set N))) :
    asGerm s t = asGerm r u ↔ asValue s t = asValue r u := by
  let F := lifts j g q
  rcases t with ⟨t,ht⟩
  rcases u with ⟨u,hu⟩
  by_cases h : t = u
  · subst u
    constructor
    · intro e
      have eq : F.germ U (j t) ht s = F.germ V (j t) hu r := by
        have eq := congrArg (fun z : Over j (proj j g q) ↦ z.val.2) e
        change (⟨j t,F.germ U (j t) ht s⟩ : F.EtaleSpace) = ⟨j t,F.germ V (j t) hu r⟩ at eq
        exact eq_of_heq (TopCat.Presheaf.EtaleSpace.mk.inj eq).2
      obtain ⟨W,hw,i,k,he⟩ := F.germ_eq (j t) ht hu s r eq
      exact Subtype.ext (Prod.ext rfl (congrArg (fun a : Lifts j g q W ↦ a.val ⟨t,hw⟩) he))
    · intro e
      obtain ⟨W,hw,le,good⟩ := hb (j t) (U ⊓ V) ⟨ht,hu⟩
      let w : ↥(j ⁻¹' (W : Set N)) := ⟨t,hw⟩
      rcases good with hempty|⟨hc,_⟩
      · exact isEmptyElim w
      have := isConnected_iff_connectedSpace.mp hc
      let i := homOfLE (le.trans inf_le_left)
      let k := homOfLE (le.trans inf_le_right)
      let a : Lifts j g q W := F.map i.op s
      let b : Lifts j g q W := F.map k.op r
      have eq : a = b := Subtype.ext (ContinuousMap.coe_injective
        (hq.eq_of_comp_eq a.val.continuous b.val.continuous
          (funext fun x ↦ (a.property x).trans (b.property x).symm) w
          (congrArg (fun z : Over g q ↦ z.val.2) e)))
      have he : F.germ U (j t) ht s = F.germ V (j t) hu r := F.germ_ext W hw i k eq
      exact Subtype.ext (Prod.ext rfl (congrArg (fun z ↦ (⟨j t,z⟩ : F.EtaleSpace)) he))
  exact ⟨fun e ↦ (h (congrArg (fun z : Over j (proj j g q) ↦ z.val.1) e)).elim,
    fun e ↦ (h (congrArg (fun z : Over g q ↦ z.val.1) e)).elim⟩

omit [TopologicalSpace O] in
private theorem germ_surj (z : Over j (proj j g q)) :
    ∃ (U : Opens N) (s : Lifts j g q U) (t : ↥(j ⁻¹' (U : Set N))), asGerm s t = z := by
  rcases z with ⟨⟨t,⟨x,a⟩⟩,(h : j t = x)⟩
  subst x
  obtain ⟨U,hu,s,rfl⟩ := (lifts j g q).exists_germ_eq a
  exact ⟨U,s,⟨t,hu⟩,rfl⟩

variable [LocallyPathConnectedSpace T] {hg : Continuous g}

/-- On the open, the germ covering restricts to the *given* pullback, not
just to a finite covering with the same fibre cardinalities. -/
theorem restrict_homeomorph (hj : Continuous j) (hb : Basis j) (hf : FinCovering q)
    (hr : ∀ x : N, ∃ U : Opens N, x ∈ U ∧ Returns j hg hf.covering U) :
    ∃ h : {z : T × (lifts j g q).EtaleSpace // j z.1 = z.2.base} ≃ₜ
        {z : T × A // g z.1 = q z.2}, ∀ z, (h z).val.1 = z.val.1 := by
  have hp := (finite_covering hj hb hf hr).covering
  have value_surj (z : Over g q) :
      ∃ (U : Opens N) (s : Lifts j g q U) (t : ↥(j ⁻¹' (U : Set N))), asValue s t = z := by
    obtain ⟨W,hw,ret⟩ := hr (j z.val.1)
    obtain ⟨U,hu,le,sm⟩ := hb _ _ hw
    have r : Returns j hg hf.covering U := fun p h ↦ ret p (fun t ↦ le (h t))
    obtain ⟨s,hs⟩ := lift_through hj sm r ⟨z.val.1,hu⟩ z.val.2 z.property.symm
    exact ⟨U,s,⟨z.val.1,hu⟩,Subtype.ext (Prod.ext rfl hs)⟩
  choose U s t ht using (germ_surj (j := j) (g := g) (q := q))
  choose V r u hu using fun z ↦ value_surj z
  let f (z : Over j (proj j g q)) := asValue (s z) (t z)
  let k (z : Over g q) := asGerm (r z) (u z)
  have fe {W : Opens N} (a : Lifts j g q W) : f ∘ asGerm a = asValue a :=
    funext fun w ↦ (overlap hb hf.covering _ a _ w).mp (ht _)
  have ke {W : Opens N} (a : Lifts j g q W) : k ∘ asValue a = asGerm a :=
    funext fun w ↦ (overlap hb hf.covering _ a _ w).mpr (hu _)
  refine ⟨⟨⟨f,k,fun z ↦ (congrFun (ke (s z)) (t z)).trans (ht z),
    fun z ↦ (congrFun (fe (r z)) (u z)).trans (hu z)⟩,?_,?_⟩,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨W,a,w,rfl⟩ := germ_surj z
    apply ((germ_chart hj hp a).continuousAt_iff (g := f) (x := w)).mp
    rw [fe]
    exact (value_chart hj hf.covering a).continuous.continuousAt
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨W,a,w,rfl⟩ := value_surj z
    apply ((value_chart hj hf.covering a).continuousAt_iff (g := k) (x := w)).mp
    rw [ke]
    exact (germ_chart hj hp a).continuous.continuousAt
  · intro z
    exact congrArg (fun y : Over j (proj j g q) ↦ y.val.1) (ht z)

end Topological

open AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Cover
local notation "s₀" => Sp.pt (RingHom.id ℂ)

/-- The input for `Component52.of_topological_extension`, with the
comparison oriented from the extended pullback to the original one. -/
theorem comparison {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} {T O A : SchFT ℂ}
    (g : T ⟶ O) (τ : A ⟶ O) [IsFinite τ.hom] [Etale τ.hom]
    (j : T.X ⟶ Y) [IsOpenImmersion j] (wj : j ≫ ρ = T.π)
    (hb : Basis (j.an (s := s₀) wj)) (hr : Positive.Whole.Component52.Returns g τ j wj) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → ρ.An s₀), FinCovering p ∧
      ∃ h : {z : T.ratPt × E // j.an wj z.1 = p z.2} ≃ₜ
        {z : T.ratPt × A.ratPt // g.pt z.1 = τ.pt z.2}, ∀ z, (h z).val.1 = z.val.1 := by
  have := ret_ratPt_locallyPathConnected T
  have hj := (j.isOpenEmbedding_an (s := s₀) wj).continuous
  obtain ⟨hp,ret⟩ := hr
  have hf : FinCovering (τ.pt : A.ratPt → O.ratPt) := ⟨hp,τ.finCovering_pt.finite_fiber⟩
  have hr' : ∀ x : ρ.An s₀, ∃ U : Opens (ρ.An s₀), x ∈ U ∧
      Returns (j.an wj) (g.continuous_pt s₀) hf.covering U := by
    intro x
    obtain ⟨V,hV,hx,r⟩ := ret x
    exact ⟨⟨V,hV⟩,hx,r⟩
  exact ⟨_,_,_,finite_covering hj hb hf hr',restrict_homeomorph hj hb hf hr'⟩

#print axioms restrict_homeomorph
#print axioms comparison
end Positive.TheoremSix.Isolated.Normal52.Return
