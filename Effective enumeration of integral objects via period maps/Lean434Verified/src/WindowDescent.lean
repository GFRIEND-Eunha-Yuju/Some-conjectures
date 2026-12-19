import PathStabilizer

/-!
# Comparing the two restrictions to a coarse window

The fibre comparison goes from the descended cover to the atlas cover. Its
continuous total map is open, so its inverse gives the desired comparison
in the other direction. We also allow the atlas cover to be pulled back to
an auxiliary scheme before restricting to the window. Local lifts into
the window suffice, since the unit arrow identifies the resulting local
comparisons on every overlap.
-/

noncomputable section
open Set Topology Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.PathGeneration
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

namespace Window
variable {X R U O E A T : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace O] [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace T]
  {s t : R → X} {W : Window s t U O} {f : E → X} {L : R → E → E} {p : A → O}
  {d : T → X} {g : T → O}

/-- Locally the two maps together come from a point of the window. -/
def LocallyLifts (W : Window s t U O) (d : T → X) (g : T → O) : Prop :=
  ∀ x, ∃ B ∈ 𝓝 x, ∃ l : B → U, Continuous l ∧
    ∀ y, W.base (l y) = g y.val ∧ W.obj (l y) = d y.val

namespace Comparison

private theorem open_fst (hg : Continuous g) (hp : IsOpenMap p) :
    IsOpenMap (fun z : {z : T × A // g z.1 = p z.2} => z.val.1) := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨B,hB,hBS⟩ := (mem_nhds_subtype _ z S).mp (hS.mem_nhds hz)
  obtain ⟨V,U,hV,hzV,hU,hzU,hVU⟩ := mem_nhds_prod_iff'.mp hB
  have hm : g z.val.1 ∈ p '' U := ⟨z.val.2,hzU,z.property.symm⟩
  refine Filter.mem_of_superset ((hV.inter ((hp _ hU).preimage hg)).mem_nhds ⟨hzV,hm⟩) ?_
  rintro x ⟨hx,y,hy,he⟩
  exact ⟨⟨(x,y),he.symm⟩,hBS (hVU ⟨hx,hy⟩),rfl⟩

omit [TopologicalSpace X] in
/-- Local injectivity on the target and openness on the source suffice. -/
private theorem open_over (hg : Continuous g) (hp : IsOpenMap p) (hf : IsLocallyInjective f)
    (k : {z : T × A // g z.1 = p z.2} → {z : T × E // d z.1 = f z.2})
    (hk : Continuous k) (h : ∀ z, (k z).val.1 = z.val.1) : IsOpenMap k := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨B,hB,hzB,inj⟩ := hf (k z).val.2
  let b := fun y : {y : T × E // d y.1 = f y.2} => y.val.2
  have cb : Continuous b := continuous_subtype_val.snd
  have ho := open_fst hg hp _ (hS.inter (hB.preimage (cb.comp hk)))
  have hm : (k z).val.1 ∈
      (fun w : {w : T × A // g w.1 = p w.2} => w.val.1) '' (S ∩ (b ∘ k) ⁻¹' B) :=
    ⟨z,⟨hz,hzB⟩,(h z).symm⟩
  refine Filter.mem_of_superset (((ho.preimage continuous_subtype_val.fst).inter
    (hB.preimage cb)).mem_nhds ⟨hm,hzB⟩) ?_
  rintro y ⟨⟨w,⟨hw,hwB⟩,he⟩,hy⟩
  have h₁ : (k w).val.1 = y.val.1 := (h w).trans he
  exact ⟨w,hw,Subtype.ext (Prod.ext h₁ (inj hwB hy
    ((k w).property.symm.trans ((congrArg d h₁).trans y.property))))⟩

variable (P : W.Comparison f L p)

/-- Fibre coordinates over a specified pair of maps out of the test space. -/
private def along (x : T) (w : U) (hb : W.base w = g x) (ho : W.obj w = d x) :
    (p ⁻¹' {g x}) ≃ (f ⁻¹' {d x}) where
  toFun y := ⟨(P.over ⟨w,hb⟩ y).val,(P.over ⟨w,hb⟩ y).property.trans ho⟩
  invFun v := (P.over ⟨w,hb⟩).symm ⟨v.val,v.property.trans ho.symm⟩
  left_inv y := (P.over ⟨w,hb⟩).symm_apply_apply y
  right_inv v := Subtype.ext (congrArg (fun a : f ⁻¹' {W.obj w} => a.val)
    ((P.over ⟨w,hb⟩).apply_symm_apply ⟨v.val,v.property.trans ho.symm⟩))

private def pullbackEquiv (l : T → U) (hb : ∀ x, W.base (l x) = g x)
    (ho : ∀ x, W.obj (l x) = d x) :
    {z : T × A // g z.1 = p z.2} ≃ {z : T × E // d z.1 = f z.2} := by
  let F := fun x => P.along (d := d) (g := g) x (l x) (hb x) (ho x)
  exact {
    toFun z := ⟨(z.val.1,(F z.val.1 ⟨z.val.2,z.property.symm⟩).val),
      (F z.val.1 ⟨z.val.2,z.property.symm⟩).property.symm⟩
    invFun z := ⟨(z.val.1,((F z.val.1).symm ⟨z.val.2,z.property.symm⟩).val),
      ((F z.val.1).symm ⟨z.val.2,z.property.symm⟩).property.symm⟩
    left_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      ((F z.val.1).symm_apply_apply ⟨z.val.2,z.property.symm⟩)))
    right_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      ((F z.val.1).apply_symm_apply ⟨z.val.2,z.property.symm⟩))) }

/-- A map into the window identifies the two pullbacks over its domain. -/
def pullbackHomeomorph (hg : Continuous g) (hp : IsOpenMap p) (hf : IsLocallyInjective f)
    (l : T → U) (hl : Continuous l) (hb : ∀ x, W.base (l x) = g x)
    (ho : ∀ x, W.obj (l x) = d x) :
    {z : T × E // d z.1 = f z.2} ≃ₜ {z : T × A // g z.1 = p z.2} := by
  let k := P.pullbackEquiv (d := d) (g := g) l hb ho
  let j : {z : T × A // g z.1 = p z.2} → {z : U × A // p z.2 = W.base z.1} := fun z =>
    ⟨(l z.val.1,z.val.2),z.property.symm.trans (hb _).symm⟩
  have hj : Continuous j := ((hl.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _
  have hk : Continuous k := (continuous_subtype_val.fst.prodMk (P.cont.comp hj)).subtype_mk _
  exact (k.toHomeomorphOfContinuousOpen hk (open_over hg hp hf k hk (fun _ => rfl))).symm

@[simp] theorem pullbackHomeomorph_fst (hg : Continuous g) (hp : IsOpenMap p)
    (hf : IsLocallyInjective f) (l : T → U) (hl : Continuous l)
    (hb : ∀ x, W.base (l x) = g x) (ho : ∀ x, W.obj (l x) = d x)
    (z : {z : T × E // d z.1 = f z.2}) :
    (P.pullbackHomeomorph hg hp hf l hl hb ho z).val.1 = z.val.1 := rfl

omit [TopologicalSpace T] in
/-- The comparison at the same object is independent of the chart lift.
This is the compatibility of the comparison with the unit arrow. -/
private theorem along_eq (e : X → R) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (unit : ∀ v, L (e (f v)) v = v) (x : T) (u v : U)
    (bu : W.base u = g x) (bv : W.base v = g x) (ou : W.obj u = d x) (ov : W.obj v = d x)
    (y : p ⁻¹' {g x}) :
    (P.along (d := d) (g := g) x u bu ou y).val = (P.along (d := d) (g := g) x v bv ov y).val := by
  let z := P.along (d := d) (g := g) x u bu ou y
  have hz : f z.val = d x := z.property
  have h := unit z.val
  rw [hz] at h
  exact h.symm.trans (P.arrow u v (e (d x)) ((es _).trans ou.symm) ((et _).trans ov.symm)
    y.val (y.property.trans bu.symm) (y.property.trans bv.symm))

include P in
/-- Arbitrary pointwise lifts define a continuous comparison provided
continuous lifts exist locally. No transition functions have to be chosen. -/
theorem pullback_of_local (hg : Continuous g) (hp : IsOpenMap p) (hf : IsLocallyInjective f)
    (e : X → R) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (unit : ∀ v, L (e (f v)) v = v) (loc : W.LocallyLifts d g) :
    ∃ k : {z : T × E // d z.1 = f z.2} ≃ₜ {z : T × A // g z.1 = p z.2},
      ∀ z, (k z).val.1 = z.val.1 := by
  have ex (x : T) : ∃ w, W.base w = g x ∧ W.obj w = d x := by
    obtain ⟨B,hB,l,_,hl⟩ := loc x
    exact ⟨_,hl ⟨x,mem_of_mem_nhds hB⟩⟩
  choose w hb ho using ex
  let Y := {z : T × A // g z.1 = p z.2}
  let k := P.pullbackEquiv (d := d) (g := g) w hb ho
  have hk : Continuous k := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨B,hB,l,cl,hl⟩ := loc z.val.1
    let C : Set Y := (fun t : Y => t.val.1) ⁻¹' B
    have hC : C ∈ 𝓝 z := continuous_subtype_val.fst.continuousAt hB
    suffices Continuous (C.domRestrict k) from
      (continuousOn_iff_continuous_domRestrict.mpr this).continuousAt hC
    let a : C → B := fun t => ⟨t.val.val.1,t.property⟩
    have ct : Continuous (fun t : C => t.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have ca : Continuous a := ct.fst.subtype_mk _
    let j : C → {z : U × A // p z.2 = W.base z.1} := fun t =>
      ⟨(l (a t),t.val.val.2),t.val.property.symm.trans (hl (a t)).1.symm⟩
    have cj : Continuous j := ((cl.comp ca).prodMk ct.snd).subtype_mk _
    apply continuous_induced_rng.mpr
    refine ct.fst.prodMk ((P.cont.comp cj).congr ?_)
    intro t
    exact P.along_eq (d := d) (g := g) e es et unit t.val.val.1 _ _
      (hl (a t)).1 (hb _) (hl (a t)).2 (ho _) ⟨t.val.val.2,t.val.property.symm⟩
  exact ⟨(k.toHomeomorphOfContinuousOpen hk (open_over hg hp hf k hk (fun _ => rfl))).symm,
    fun _ => rfl⟩

end Comparison
end Window

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {N V O A T B X : SchFT ℂ} {R U : Type} [TopologicalSpace U]

namespace Window.Comparison

private theorem etale_points (q : V ⟶ N) [Etale q.hom] :
    IsLocalHomeomorph (q.pt : V.ratPt → N.ratPt) :=
  HolIsoAt.isLocalHomeomorph q.holIsoAt_pt

/-- The window itself may already be on the scheme carrying the cover `q`. -/
theorem analytic {s t : R → N.ratPt} {W : Window s t U O.ratPt}
    {L : R → V.ratPt → V.ratPt} (u : T ⟶ N) (g : T ⟶ O) (q : V ⟶ N) (π : A ⟶ O)
    [Etale q.hom] [Etale π.hom] (P : W.Comparison q.pt L (π.pt : A.ratPt → O.ratPt))
    (l : T.ratPt → U) (hl : Continuous l) (hb : ∀ x, W.base (l x) = g.pt x)
    (ho : ∀ x, W.obj (l x) = u.pt x) :
    ∃ e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
          {z : T.ratPt × A.ratPt // g.pt z.1 = π.pt z.2}, ∀ z, (e z).val.1 = z.val.1 :=
  ⟨P.pullbackHomeomorph (g.continuous_pt _) (etale_points π).isOpenMap
    (etale_points q).isLocallyInjective l hl hb ho, fun _ => rfl⟩

/-- Pulling back an algebraic cartesian square once more along `u` identifies
its two analytic restrictions. The map on second coordinates is `i.pt`. -/
private theorem rebase (u : T ⟶ N) (q : V ⟶ N) (i : V ⟶ B) (d : N ⟶ X) (r : B ⟶ X)
    [Etale r.hom] (sq : IsPullback q.hom i.hom d.hom r.hom) :
    ∃ e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
          {z : T.ratPt × B.ratPt // d.pt (u.pt z.1) = r.pt z.2}, ∀ z, (e z).val.1 = z.val.1 := by
  have et : Etale q.hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  let Y := {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2}
  let Z := {z : T.ratPt × B.ratPt // d.pt (u.pt z.1) = r.pt z.2}
  have w : q ≫ d = i ≫ r := SFT.Hom.ext sq.w
  let k : Y → Z := fun z => ⟨(z.val.1,i.pt z.val.2),by
    change d.pt (u.pt z.val.1) = r.pt (i.pt z.val.2)
    rw [z.property,← SFT.pt_comp,← SFT.pt_comp,w]⟩
  have hk : Continuous k := (continuous_subtype_val.fst.prodMk
    ((i.continuous_pt _).comp continuous_subtype_val.snd)).subtype_mk _
  have bj : Function.Bijective k := by
    constructor
    · intro x y h
      have ht : x.val.1 = y.val.1 := congrArg (fun z : Z => z.val.1) h
      apply Subtype.ext
      refine Prod.ext ht (Subtype.ext (sq.isEmbedding_pt.injective (Prod.ext ?_ ?_)))
      · exact congrArg Subtype.val (x.property.symm.trans ((congrArg u.pt ht).trans y.property))
      · exact congrArg (fun z : Z => z.val.2.val) h
    · intro z
      let x := u.pt z.val.1
      have h : d.hom.pt x.val = r.hom.pt z.val.2.val := congrArg Subtype.val z.property
      let v : V.ratPt := ⟨sq.ptLift x.val z.val.2.val h,by
        erw [← q.over,Scheme.pt.pt_comp,IsPullback.ptLift_fst,x.property]⟩
      have hv : q.pt v = x := Subtype.ext (sq.ptLift_fst _ _ h)
      exact ⟨⟨(z.val.1,v),hv.symm⟩,Subtype.ext (Prod.ext rfl (Subtype.ext (sq.ptLift_snd _ _ h)))⟩
  have op := open_over (d := d.pt ∘ u.pt) (u.continuous_pt _) (etale_points q).isOpenMap
    (etale_points r).isLocallyInjective k hk (fun _ => rfl)
  exact ⟨(Equiv.ofBijective k bj).toHomeomorphOfContinuousOpen hk op,fun _ => rfl⟩

end Window.Comparison

namespace ComplexAtlas.ActionModel
variable {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}
    {E G : Type} [TopologicalSpace E] [Group G] {p : E → J.obj.ratPt} {a : G → E → E}
    {L : J.arr.ratPt → E → E} {b : E} {H : Subgroup G} {Q : FiniteImage H}
    {W : Window J.source J.target U O.ratPt} (M : J.ActionModel p a L b Q)

/-- Use any chosen algebraic pullback of the action model to `N`. -/
theorem analytic_of_pullback (u : T ⟶ N) (g : T ⟶ O) (q : V ⟶ N) (π : A ⟶ O)
    [Etale π.hom] (d : N ⟶ J.obj) (i : V ⟶ M.V)
    (sq : IsPullback q.hom i.hom d.hom M.cover.hom)
    (P : W.Comparison M.cover.pt M.act (π.pt : A.ratPt → O.ratPt))
    (l : T.ratPt → U) (hl : Continuous l) (hb : ∀ x, W.base (l x) = g.pt x)
    (ho : ∀ x, W.obj (l x) = d.pt (u.pt x)) :
    ∃ e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
          {z : T.ratPt × A.ratPt // g.pt z.1 = π.pt z.2}, ∀ z, (e z).val.1 = z.val.1 := by
  obtain ⟨e,he⟩ := Window.Comparison.rebase u q i d M.cover sq
  let k := P.pullbackHomeomorph (d := d.pt ∘ u.pt) (g.continuous_pt _)
    (Window.Comparison.etale_points π).isOpenMap M.covering.isLocalHomeomorph.isLocallyInjective
    l hl hb ho
  exact ⟨e.trans k,he⟩

/-- Construct the finite étale cover of `N` by base change of the model.
The two maps from `T` only have to factor through the window locally. -/
theorem analytic_of_local (u : T ⟶ N) (g : T ⟶ O) (π : A ⟶ O) [Etale π.hom] (d : N ⟶ J.obj)
    (P : W.Comparison M.cover.pt M.act (π.pt : A.ratPt → O.ratPt))
    (loc : W.LocallyLifts (d.pt ∘ u.pt) g.pt) :
    ∃ (V : SchFT ℂ) (q : V ⟶ N), IsFinite q.hom ∧ Etale q.hom ∧
      ∃ e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
            {z : T.ratPt × A.ratPt // g.pt z.1 = π.pt z.2}, ∀ z, (e z).val.1 = z.val.1 := by
  have sq := SFT.pullback_hom d M.cover
  obtain ⟨e,he⟩ := Window.Comparison.rebase u _ _ d M.cover sq
  obtain ⟨k,hk⟩ := P.pullback_of_local (g.continuous_pt _)
    (Window.Comparison.etale_points π).isOpenMap M.covering.isLocalHomeomorph.isLocallyInjective
    J.identityPt J.es J.et M.laws.unit loc
  exact ⟨pullback d M.cover,pullback.fst d M.cover,
    MorphismProperty.of_isPullback (P := @IsFinite) sq.flip M.fin,
    MorphismProperty.of_isPullback (P := @Etale) sq.flip M.etale,
    e.trans k,fun z => (hk (e z)).trans (he z)⟩

/-- Construct the finite étale cover of `N` by base change of the model.
Only the two maps from `T` have to factor through the window. -/
theorem analytic (u : T ⟶ N) (g : T ⟶ O) (π : A ⟶ O) [Etale π.hom] (d : N ⟶ J.obj)
    (P : W.Comparison M.cover.pt M.act (π.pt : A.ratPt → O.ratPt))
    (l : T.ratPt → U) (hl : Continuous l) (hb : ∀ x, W.base (l x) = g.pt x)
    (ho : ∀ x, W.obj (l x) = d.pt (u.pt x)) :
    ∃ (V : SchFT ℂ) (q : V ⟶ N), IsFinite q.hom ∧ Etale q.hom ∧
      ∃ e : {z : T.ratPt × V.ratPt // u.pt z.1 = q.pt z.2} ≃ₜ
            {z : T.ratPt × A.ratPt // g.pt z.1 = π.pt z.2}, ∀ z, (e z).val.1 = z.val.1 := by
  apply M.analytic_of_local u g π d P
  intro x
  exact ⟨Set.univ,Filter.univ_mem,l ∘ Subtype.val,hl.comp continuous_subtype_val,
    fun y => ⟨hb y.val,ho y.val⟩⟩

end ComplexAtlas.ActionModel

#print axioms Window.Comparison.pullbackHomeomorph
#print axioms Window.Comparison.pullback_of_local
#print axioms Window.Comparison.analytic
#print axioms ComplexAtlas.ActionModel.analytic_of_pullback
#print axioms ComplexAtlas.ActionModel.analytic_of_local
#print axioms ComplexAtlas.ActionModel.analytic

end Positive.PathGeneration
end
