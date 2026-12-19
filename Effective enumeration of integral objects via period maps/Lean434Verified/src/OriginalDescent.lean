import PathStabilizer

/-!
# §4.2. Descent of the original covering to the coarse open

We quotient the pullback of the original covering by the arrows between
window lifts of the same coarse point. Trivial inertia gives uniqueness of
a representative over a specified lift. Openness on the double overlap
makes this representative continuous in a local section of the window.
The covering charts descend even for infinite or empty fibres.
-/

noncomputable section
open Set Topology
namespace Positive.PathGeneration.Window
open TransportAdapter
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {X R U V E Y : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace Y]
    {s t : R → X} {e : X → R} {m : Composition s t} {f : E → X} {L : R → E → E}
    {v : Y → V} (W : Window s t U V)

/-- The inertia condition is only imposed above the window. -/
def TrivialInertia (f : E → X) (L : R → E → E) : Prop :=
  ∀ u r, s r = W.obj u → t r = W.obj u → ∀ z, f z = W.obj u → L r z = z

/-- The image of each open set of arrows is open in the double overlap.
This only concerns the geometry of the window. -/
def OpenArrows : Prop :=
  ∀ S : Set R, IsOpen S → IsOpen {p : {p : U × U // W.base p.1 = W.base p.2} |
    ∃ r ∈ S, s r = W.obj p.val.1 ∧ t r = W.obj p.val.2}

/-- The coarse map is constant along the arrows above the window. -/
def RespectsArrows : Prop :=
  ∀ u w r, s r = W.obj u → t r = W.obj w → W.base u = W.base w

/-- In the open part of the atlas we can use openness of the source
projection. Local injectivity over the coarse base pins down the target. -/
theorem openArrows_of_open (ho : IsOpenMap W.obj) (hs : IsOpenMap s)
    (ht : Continuous t) (hc : W.RespectsArrows) : W.OpenArrows := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨r,hr,hr₁,hr₂⟩
  obtain ⟨B,hB,hp,inj⟩ := W.etale.isLocallyInjective p.val.2
  let A := S ∩ t ⁻¹' (W.obj '' B)
  have hA : IsOpen (s '' A) := hs _ (hS.inter ((ho _ hB).preimage ht))
  have h₁ : W.obj p.val.1 ∈ s '' A := ⟨r,⟨hr,p.val.2,hp,hr₂.symm⟩,hr₁⟩
  refine Filter.mem_of_superset (((hA.preimage (W.cont.comp continuous_subtype_val.fst)).inter
    (hB.preimage continuous_subtype_val.snd)).mem_nhds ⟨h₁,hp⟩) ?_
  rintro z ⟨⟨a,⟨ha,w,hw,he⟩,hsrc⟩,hz⟩
  have hwz : w = z.val.2 := inj hw hz ((hc _ _ a hsrc he.symm).symm.trans z.property)
  exact ⟨a,ha,hsrc,he.symm.trans (congrArg W.obj hwz)⟩

/-- The restriction of the original total space to the window. -/
private abbrev Chart (f : E → X) := {p : U × E // f p.2 = W.obj p.1}

private def rep (u : U) (z : f ⁻¹' {W.obj u}) : W.Chart f := ⟨(u,z.val),z.property⟩

/-- Only these properties of the orbit quotient will be needed below. -/
private structure OrbitMap (f : E → X) (L : R → E → E) (q : W.Chart f → Y) (v : Y → V) : Prop where
  quot : IsQuotientMap q
  proj : ∀ p, v (q p) = W.base p.val.1
  identify : ∀ p w : W.Chart f, W.base p.val.1 = W.base w.val.1 → ∀ r,
    s r = W.obj p.val.1 → t r = W.obj w.val.1 → L r p.val.2 = w.val.2 → q p = q w
  unique : ∀ p w : W.Chart f, p.val.1 = w.val.1 → q p = q w → p = w

private theorem orbit_quotient (h : ActionLaws s t e m f L) (hi : W.TrivialInertia f L) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : W.Chart f → Y) (v : Y → V),
      W.OrbitMap f L q v := by
  let rel (p w : W.Chart f) : Prop := W.base p.val.1 = W.base w.val.1 ∧
    ∃ r, s r = W.obj p.val.1 ∧ t r = W.obj w.val.1 ∧ L r p.val.2 = w.val.2
  have equiv : Equivalence rel := by
    constructor
    · intro p
      obtain ⟨r,hs,ht⟩ := W.overlap p.val.1 p.val.1 rfl
      exact ⟨rfl,r,hs,ht,hi _ r hs ht _ p.property⟩
    · rintro p w ⟨hb,r,hs,ht,hr⟩
      obtain ⟨a,has,hat⟩ := W.overlap _ _ hb.symm
      let d : Pairs s t := ⟨(r,a),ht.trans has.symm⟩
      refine ⟨hb.symm,a,has,hat,?_⟩
      rw [← hr]
      exact (h.comp d _ (hs.trans p.property.symm)).trans
        (hi _ _ ((m.src d).trans hs) ((m.tgt d).trans hat) _ p.property)
    · rintro p w z ⟨hb,r,hs,ht,hr⟩ ⟨hb',a,has,hat,ha⟩
      let d : Pairs s t := ⟨(r,a),ht.trans has.symm⟩
      exact ⟨hb.trans hb',m.mul d,(m.src d).trans hs,(m.tgt d).trans hat,
        (h.comp d _ (hs.trans p.property.symm)).symm.trans ((congrArg (L a) hr).trans ha)⟩
  let D : Setoid (W.Chart f) := ⟨rel,equiv⟩
  let v : Quotient D → V := Quotient.lift (fun p => W.base p.val.1) (fun _ _ hr => hr.1)
  refine ⟨Quotient D, inferInstance, Quotient.mk D, v, isQuotientMap_quotient_mk',
    fun _ => rfl, fun _ _ hb r hs ht hr => Quotient.sound ⟨hb,r,hs,ht,hr⟩, ?_⟩
  intro p w hp he
  obtain ⟨_,r,hs,ht,hr⟩ : rel p w := Quotient.exact he
  have hz := hi _ r hs (ht.trans (congrArg W.obj hp.symm)) _ p.property
  exact Subtype.ext (Prod.ext hp (hz.symm.trans hr))

namespace OrbitMap
variable {W} {q : W.Chart f → Y} (D : W.OrbitMap f L q v) (h : ActionLaws s t e m f L)

omit [TopologicalSpace R] in
include D in
private theorem continuous : Continuous v :=
  D.quot.continuous_iff.mpr ((W.etale.continuous.comp continuous_subtype_val.fst).congr
    fun p => (D.proj p).symm)

include D h in
private theorem fibres : ∃ F : ∀ u, (v ⁻¹' {W.base u}) ≃ (f ⁻¹' {W.obj u}),
    ∀ u y, q (W.rep u (F u y)) = y.val := by
  let k (u : U) (z : f ⁻¹' {W.obj u}) : v ⁻¹' {W.base u} := ⟨q (W.rep u z),D.proj _⟩
  have bij (u : U) : Function.Bijective (k u) := by
    constructor
    · intro z w he
      exact Subtype.ext (congrArg (fun p : W.Chart f => p.val.2)
        (D.unique (W.rep u z) (W.rep u w) rfl (congrArg Subtype.val he)))
    · intro y
      obtain ⟨p,hp⟩ := D.quot.surjective y.val
      have hb : W.base p.val.1 = W.base u :=
        (D.proj p).symm.trans ((congrArg v hp).trans y.property)
      obtain ⟨r,hs,ht⟩ := W.overlap _ _ hb
      let z : f ⁻¹' {W.obj u} := ⟨L r p.val.2,(h.target r _ (hs.trans p.property.symm)).trans ht⟩
      exact ⟨z,Subtype.ext ((D.identify p (W.rep u z) hb r hs ht rfl).symm.trans hp)⟩
  exact ⟨fun u => (Equiv.ofBijective (k u) (bij u)).symm,fun u y =>
    congrArg Subtype.val ((Equiv.ofBijective (k u) (bij u)).apply_symm_apply y)⟩

include D h in
private theorem arrow (p w : W.Chart f) (he : q p = q w) (r : R)
    (hs : s r = W.obj p.val.1) (ht : t r = W.obj w.val.1) : L r p.val.2 = w.val.2 := by
  let z : W.Chart f := ⟨(w.val.1,L r p.val.2),(h.target r _ (hs.trans p.property.symm)).trans ht⟩
  have hb := (D.proj p).symm.trans ((congrArg v he).trans (D.proj w))
  have hz := D.identify p z hb r hs ht rfl
  exact congrArg (fun a : W.Chart f => a.val.2) (D.unique z w rfl (hz.symm.trans he))

include D h in
/-- Moving a representative to a continuously varying lift is continuous.
No continuous choice of the arrow is needed. -/
private theorem move {Z : Type} [TopologicalSpace Z] (ho : W.OpenArrows)
    (p w : Z → W.Chart f) (hp : Continuous p) (hw : Continuous fun z => (w z).val.1)
    (he : ∀ z, q (p z) = q (w z)) : Continuous fun z => (w z).val.2 := by
  let d : Z → {a : U × U // W.base a.1 = W.base a.2} := fun z =>
    ⟨((p z).val.1,(w z).val.1), (D.proj _).symm.trans ((congrArg v (he z)).trans (D.proj _))⟩
  have hd : Continuous d := ((continuous_subtype_val.fst.comp hp).prodMk hw).subtype_mk _
  rw [continuous_def]
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨r,hs,ht⟩ := W.overlap _ _ (d z).property
  let a : {a : R × E // s a.1 = f a.2} := ⟨(r,(p z).val.2),hs.trans (p z).property.symm⟩
  have ha : L a.val.1 a.val.2 ∈ O := by
    change L r (p z).val.2 ∈ O
    rw [D.arrow h _ _ (he z) r hs ht]
    exact hz
  obtain ⟨B,hB,hBO⟩ := (mem_nhds_subtype _ a _).mp ((hO.preimage h.continuous).mem_nhds ha)
  obtain ⟨S,T,hS,hr,hT,hpT,hST⟩ := mem_nhds_prod_iff'.mp hB
  have hdS := ((ho S hS).preimage hd).mem_nhds (x := z) ⟨r,hr,hs,ht⟩
  have hdT := (hT.preimage (continuous_subtype_val.snd.comp hp)).mem_nhds (x := z) hpT
  refine Filter.mem_of_superset (Filter.inter_mem hdS hdT) ?_
  rintro x ⟨⟨r',hr',hs',ht'⟩,hx⟩
  change (w x).val.2 ∈ O
  rw [← D.arrow h _ _ (he x) r' hs' ht']
  exact hBO (a := ⟨(r',(p x).val.2),hs'.trans (p x).property.symm⟩) (hST ⟨hr',hx⟩)

include D h in
private theorem section_cont (ho : W.OpenArrows) {B : Set Y} (hB : IsOpen B)
    (w : B → W.Chart f) (hw : Continuous fun z => (w z).val.1)
    (he : ∀ z, q (w z) = z.val) : Continuous fun z => (w z).val.2 := by
  have hq := D.quot.restrictPreimage_isOpen hB
  apply hq.continuous_iff.mpr
  exact D.move h ho Subtype.val (w ∘ B.restrictPreimage q) continuous_subtype_val
    (hw.comp hq.continuous) (fun z => (he (B.restrictPreimage q z)).symm)

include D h in
private theorem total_cont (ho : W.OpenArrows)
    (F : ∀ u, (v ⁻¹' {W.base u}) ≃ (f ⁻¹' {W.obj u}))
    (hF : ∀ u y, q (W.rep u (F u y)) = y.val) :
    Continuous (fun z : {z : U × Y // v z.2 = W.base z.1} =>
      (F z.val.1 ⟨z.val.2,z.property⟩).val) := by
  let Z := {z : U × Y // v z.2 = W.base z.1}
  let k : Z → W.Chart f := fun z => W.rep z.val.1 (F z.val.1 ⟨z.val.2,z.property⟩)
  have hk (z : Z) : q (k z) = z.val.2 := hF _ _
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨a,ha,he⟩ := W.etale z.val.1
  let B := v ⁻¹' a.target
  let l : B → U := fun y => a.symm (v y.val)
  have hl : Continuous l := a.continuousOn_symm.comp_continuous
    (D.continuous.comp continuous_subtype_val) (fun y => y.property)
  have hb (y : B) : v y.val = W.base (l y) := by rw [he]; exact (a.right_inv y.property).symm
  let j : B → Z := fun y => ⟨(l y,y.val),hb y⟩
  have hc := D.section_cont h ho (a.open_target.preimage D.continuous) (k ∘ j) hl (fun y => hk _)
  let A : Set Z := {w | w.val.1 ∈ a.source}
  have hA : A ∈ 𝓝 z := (a.open_source.preimage continuous_subtype_val.fst).mem_nhds ha
  apply ContinuousOn.continuousAt _ hA
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hg (w : A) : v w.val.val.2 = a w.val.val.1 := w.val.property.trans (congrFun he _)
  let g : A → B := fun w => ⟨w.val.val.2,by
    change v w.val.val.2 ∈ a.target
    rw [hg]; exact a.map_source w.property⟩
  have cg : Continuous g := (continuous_subtype_val.snd.comp continuous_subtype_val).subtype_mk _
  refine (hc.comp cg).congr fun w => ?_
  have je : j (g w) = w.val := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change a.symm (v w.val.val.2) = w.val.val.1
    rw [hg]; exact a.left_inv w.property
  exact congrArg (fun p : Z => (k p).val.2) je

omit [TopologicalSpace R] in
include D in
/-- A local section of the window transfers any covering chart on the
original space to a chart on the orbit quotient, with the very same sheets. -/
private theorem triv (P : W.Comparison f L v)
    (hF : ∀ u y, q (W.rep u (P.fiber u y)) = y.val)
    {I : Type} [TopologicalSpace I] {B : Set V} {A : Set X}
    (l : B → U) (hl : Continuous l) (hb : ∀ x : B, W.base (l x) = x.val)
    (ha : ∀ x : B, W.obj (l x) ∈ A)
    (H : f ⁻¹' A ≃ₜ A × I) (hH : ∀ z, (H z).1.val = f z.val) :
    ∃ K : v ⁻¹' B ≃ₜ B × I, ∀ y, (K y).1.val = v y.val := by
  let b : v ⁻¹' B → B := fun y => ⟨v y.val,y.property⟩
  have cb : Continuous b := (D.continuous.comp continuous_subtype_val).subtype_mk _
  let j : v ⁻¹' B → {z : U × Y // v z.2 = W.base z.1} := fun y =>
    ⟨(l (b y),y.val),(hb (b y)).symm⟩
  have cj : Continuous j := ((hl.comp cb).prodMk continuous_subtype_val).subtype_mk _
  let z (y : v ⁻¹' B) := P.fiber (l (b y)) ⟨y.val,(hb (b y)).symm⟩
  have hz (y) : f (z y).val = W.obj (l (b y)) := (z y).property
  let a : v ⁻¹' B → f ⁻¹' A := fun y => ⟨(z y).val,by rw [mem_preimage,hz]; exact ha _⟩
  have ca : Continuous a := (P.cont.comp cj).subtype_mk _
  let lift : B × I → f ⁻¹' A := fun p => H.symm (⟨W.obj (l p.1),ha _⟩,p.2)
  have cl : Continuous lift := H.symm.continuous.comp
    (((W.cont.comp (hl.comp continuous_fst)).subtype_mk _).prodMk continuous_snd)
  have hs (p : B × I) : H (lift p) = (⟨W.obj (l p.1),ha _⟩,p.2) := H.apply_symm_apply _
  have hs' (p : B × I) : f (lift p).val = W.obj (l p.1) := by rw [← hH,hs]
  let r : B × I → W.Chart f := fun p => ⟨(l p.1,(lift p).val),hs' p⟩
  have cr : Continuous r := ((hl.comp continuous_fst).prodMk
    (continuous_subtype_val.comp cl)).subtype_mk _
  have hb' (p) : v (q (r p)) = p.1.val := (D.proj _).trans (hb _)
  let k : B × I → v ⁻¹' B := fun p => ⟨q (r p),by rw [mem_preimage,hb']; exact p.1.property⟩
  let g : v ⁻¹' B → B × I := fun y => (b y,(H (a y)).2)
  have hg (y) : q (W.rep (l (b y)) (z y)) = y.val := hF _ _
  refine ⟨{ toFun := g, invFun := k, left_inv := ?_, right_inv := ?_
            continuous_toFun := cb.prodMk (H.continuous.comp ca).snd
            continuous_invFun := (D.quot.continuous.comp cr).subtype_mk _ },fun _ => rfl⟩
  · intro y
    have he : lift (g y) = a y := H.injective ((hs _).trans
      (Prod.ext (Subtype.ext ((hz y).symm.trans (hH (a y)).symm)) rfl))
    have er : r (g y) = W.rep (l (b y)) (z y) :=
      Subtype.ext (Prod.ext rfl (congrArg Subtype.val he))
    exact Subtype.ext ((congrArg q er).trans (hg y))
  · intro p
    have be : b (k p) = p.1 := Subtype.ext (hb' p)
    have er := D.unique (W.rep (l (b (k p))) (z (k p))) (r p) (congrArg l be) (hg (k p))
    have ea : a (k p) = lift p := Subtype.ext (congrArg (fun p : W.Chart f => p.val.2) er)
    have ei := congrArg Prod.snd ((congrArg H ea).trans (hs p))
    exact Prod.ext be ei

omit [TopologicalSpace R] in
include D in
private theorem covering (hf : IsCoveringMap f) (P : W.Comparison f L v)
    (hF : ∀ u y, q (W.rep u (P.fiber u y)) = y.val) : IsCoveringMap v := by
  intro x
  obtain ⟨u,rfl⟩ := W.onto x
  obtain ⟨a,hu,e⟩ := W.etale u
  obtain ⟨hd,A,hx,hA,_,H,hH⟩ := hf (W.obj u)
  let B := a.target ∩ a.symm ⁻¹' (W.obj ⁻¹' A)
  have hB : IsOpen B := a.symm.isOpen_inter_preimage (hA.preimage W.cont)
  have hxB : W.base u ∈ B := by
    rw [e]
    refine ⟨a.map_source hu,?_⟩
    change W.obj (a.symm (a u)) ∈ A
    rwa [a.left_inv hu]
  let l : B → U := fun y => a.symm y.val
  have hl : Continuous l := a.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun y => y.property.1)
  have hb (y : B) : W.base (l y) = y.val := by rw [e]; exact a.right_inv y.property.1
  obtain ⟨K,hK⟩ := D.triv P hF l hl hb (A := A) (fun y => y.property.2) H hH
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := f ⁻¹' {W.obj u})
    ⟨hd,B,hxB,hB,hB.preimage D.continuous,K,hK⟩

end OrbitMap

/-- Descent of the original system on the window. The comparison and the
covering are both constructed from the orbit relation on the pullback. -/
theorem originalDescent (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    (ho : W.OpenArrows) (hi : W.TrivialInertia f L) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison f L v) := by
  obtain ⟨Y,tY,q,v,D⟩ := W.orbit_quotient h hi
  obtain ⟨F,hF⟩ := D.fibres h
  have arrow : ∀ u w r, s r = W.obj u → t r = W.obj w → ∀ y (hu : v y = W.base u)
      (hw : v y = W.base w), L r (F u ⟨y,hu⟩).val = (F w ⟨y,hw⟩).val := by
    intro u w r hs ht y hu hw
    exact D.arrow h (W.rep u (F u ⟨y,hu⟩)) (W.rep w (F w ⟨y,hw⟩))
      ((hF u ⟨y,hu⟩).trans (hF w ⟨y,hw⟩).symm) r hs ht
  let P : W.Comparison f L v := ⟨F,D.total_cont h ho F hF,arrow⟩
  exact ⟨Y,tY,v,D.covering hf P hF,⟨P⟩⟩

/-- A criterion in terms of the open atlas map and the two projections of
the arrow space. No local choice of arrows or extra path hypothesis. -/
theorem originalDescent_of_open (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    (ho : IsOpenMap W.obj) (hs : IsOpenMap s) (ht : Continuous t)
    (hc : W.RespectsArrows) (hi : W.TrivialInertia f L) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison f L v) :=
  W.originalDescent hf h (W.openArrows_of_open ho hs ht hc) hi

omit [TopologicalSpace R] in
/-- Every comparison forces trivial inertia on the window, even without
the covering hypothesis on the comparison space. -/
theorem Comparison.trivialInertia {W : Window s t U V} (P : W.Comparison f L v) :
    W.TrivialInertia f L := by
  intro u r hs ht z hz
  obtain ⟨y,hy⟩ := (P.fiber u).surjective ⟨z,hz⟩
  have he : (P.fiber u y).val = z := congrArg Subtype.val hy
  rw [← he]
  exact P.arrow u u r hs ht y.val y.property y.property

/-- Under openness on the double overlap, trivial inertia is the exact
obstruction to descent of the original covering. -/
theorem originalDescent_iff (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)
    (ho : W.OpenArrows) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (v : Y → V),
      IsCoveringMap v ∧ Nonempty (W.Comparison f L v)) ↔ W.TrivialInertia f L := by
  refine ⟨?_,W.originalDescent hf h ho⟩
  rintro ⟨_,_,_,_,⟨P⟩⟩
  exact P.trivialInertia

#print axioms originalDescent
#print axioms originalDescent_of_open
#print axioms originalDescent_iff

end Positive.PathGeneration.Window
end
