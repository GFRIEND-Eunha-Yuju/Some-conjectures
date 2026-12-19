import TestTwist58Chi
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! Affine pull-push on any square of finite maps, in OAI's stalk sheaves. -/
private lemma secLE (g : X ⟶ Y) {U : X.Opens} {V : Y.Opens} (e : U ≤ g ⁻¹ᵁ V) :
    g.appLE V U e ≫ (X.secEquiv U).toCommRingCatIso.hom =
      (Y.secEquiv V).toCommRingCatIso.hom ≫ CommRingCat.ofHom (g.map𝒪.appLE e) := by
  apply ConcreteCategory.hom_ext
  intro s
  refine (X.secEquiv_res (homOfLE e) (g.app V s)).trans ?_
  rw [g.secEquiv_app]
  rfl

variable (f : Y ⟶ X) [IsFinite f] (j : Z ⟶ X) [IsFinite j]
    (p : W ⟶ Z) (q : W ⟶ Y) [IsFinite q] (sq : IsPullback p q j f)
include sq in
omit [IsFinite q] in
private lemma apps {U : X.Opens} (h : IsAffineOpen U)
    (e : q ⁻¹ᵁ f ⁻¹ᵁ U ≤ p ⁻¹ᵁ j ⁻¹ᵁ U) :
    IsPushout (CommRingCat.ofHom (f.map𝒪.app U)) (CommRingCat.ofHom (j.map𝒪.app U))
      (CommRingCat.ofHom (q.map𝒪.app (f ⁻¹ᵁ U))) (CommRingCat.ofHom (p.map𝒪.appLE e)) := by
  have po := (isIso_pushoutSection_iff sq (US := U) (UT := f ⁻¹ᵁ U) (UX := j ⁻¹ᵁ U)
    le_rfl le_rfl (UY := q ⁻¹ᵁ f ⁻¹ᵁ U) (inf_eq_right.mpr e).symm).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ h (h.preimage f) (h.preimage j))
  exact po.flip.of_iso (X.secEquiv U).toCommRingCatIso (Y.secEquiv _).toCommRingCatIso
    (Z.secEquiv _).toCommRingCatIso (W.secEquiv _).toCommRingCatIso
    (secLE _ _) (secLE _ _) (secLE _ _) (secLE _ _)

include sq in
theorem finiteBC {M : ModSh.{0,0,0} X.𝒪} {N : ModSh.{0,0,0} Z.𝒪}
    {c : Map j.map𝒪 M N} (hc : c.IsPush) (hm : M.QC) (hn : N.QC) :
    ∃ u : Map f.map𝒪 M (q.map𝒪.pushMod (p.map𝒪.pullMod N)), u.IsBC := by
  let v := p.map𝒪.unitMod N
  let d := q.map𝒪.counitMod (p.map𝒪.pullMod N)
  have hd : d.IsPush := q.map𝒪.isPush_counitMod _
  have hv : v.IsBC := p.map𝒪.isBC_unitMod _
  have geo : (TopSite.map j.cts).comp (TopSite.map p.cts) =
      (TopSite.map f.cts).comp (TopSite.map q.cts) := by
    rw [← TopSite.map_comp, ← TopSite.map_comp]
    exact congrArg TopSite.map (congrArg Scheme.Hom.cts sq.w)
  have raw (s : X.𝒪.Raw) : (q.map𝒪.comp f.map𝒪).rawMap s = p.map𝒪.rawMap (j.map𝒪.rawMap s) := by
    change (q.map𝒪.topComp f.map𝒪).rawMap s = (p.map𝒪.topComp j.map𝒪).rawMap s
    rw [← Scheme.Hom.map𝒪_comp, ← Scheme.Hom.map𝒪_comp]
    exact congrArg (fun g : W ⟶ X => g.map𝒪.rawMap s) sq.w.symm
  let z := v.compAs c (q.map𝒪.comp f.map𝒪) geo raw
  let u := hd.liftMap z
  have E (s) : d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s) :=
    (show d.rawMap (u.rawMap s) = z.rawMap s from funext fun w => hd.liftMap_apply _ _ _).trans
      (v.compAs_rawMap_apply c _ _ _ _)
  refine ⟨u, fun y => ?_⟩
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : X.Opens) from trivial)
  have hV := hU.preimage f
  have e : q ⁻¹ᵁ f ⁻¹ᵁ U ≤ p ⁻¹ᵁ j ⁻¹ᵁ U := by
    change (q ≫ f) ⁻¹ᵁ U ≤ (p ≫ j) ⁻¹ᵁ U
    rw [sq.w]
  have h := hn.isBC_appLE (hU.preimage j) (hV.preimage q) v e (fun w _ => hv w)
  have bu : IsBC (f.map𝒪.app U) (u.app U) := by
    refine h.restrict_pushout_bijective (apps f j p q sq hU e) _ (c.app U) (d.app _)
      (hc.bijective_app _) (hd.bijective_app _) ?_
    intro s
    ext w hw
    have t := congrFun (E s.extend) w
    change d w (u (q w) (s.extend (f (q w)))) = v w (c (p w) (s.extend (j (p w)))) at t
    rw [s.extend_of_mem hw.down, s.extend_of_mem (e hw.down)] at t
    exact t
  have b1 := hm.isBC_germ hU (f y) ⟨hy⟩
  have b2 := ((hv.qc hn).pushMod q).isBC_germ hV y ⟨hy⟩
  exact b1.of_comp (u y) (b2.comp bu)

theorem selfBC (a b : W ⟶ Y) [IsFinite b] (h : IsPullback a b f f)
    {N : ModSh.{0,0,0} Y.𝒪} (hn : N.QC) :
    ∃ u : Map f.map𝒪 (f.map𝒪.pushMod N) (b.map𝒪.pushMod (a.map𝒪.pullMod N)), u.IsBC :=
  finiteBC f f a b h (f.map𝒪.isPush_counitMod N) (hn.pushMod f) hn

#print axioms finiteBC
#print axioms selfBC
end Q478.Twist58
