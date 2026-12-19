import WholeFiniteDescent
import WholeKCompatibility
import PositiveSpreadArrow
import PositiveActionPullback

/-! # Descending a specified geometric arrow between fixed models

Use the limit argument of `PositiveSpreadArrow`, keeping the comparison with
that very arrow. Descend its projection to the fixed target, then lift to any
chosen stage model. Only the source must be qcqs and only the target locally
of finite presentation. The field bound is independent of the choices of
models and comparison maps at all later stages. -/

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

/-- Spread an arrow over a good base tower. The comparison maps are prescribed,
not just up to automorphisms of the source and target. -/
theorem spread_arrow_over_base {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {S : Tower (WithTop I)} [S.Good] {B : Scheme.{0}} {g : ∀ i, S.obj i ⟶ B}
    (hg : S.Natural (Tower.const _ B) g)
    {X₀ Y₀ X Y : Scheme.{0}} {πX : X₀ ⟶ B} {πY : Y₀ ⟶ B}
    [QuasiCompact πX] [QuasiSeparated πX] [LocallyOfFinitePresentation πY]
    {tX : X ⟶ X₀} {tY : Y ⟶ Y₀} {ρX : X ⟶ S.obj ⊤} {ρY : Y ⟶ S.obj ⊤}
    (sx : IsPullback tX ρX πX (g ⊤)) (sy : IsPullback tY ρY πY (g ⊤))
    (f : X ⟶ Y) (hf : f ≫ ρY = ρX) :
    ∀ᶠ i : I in atTop, ∀ {Xi Yi : Scheme.{0}} {uX : Xi ⟶ X₀} {uY : Yi ⟶ Y₀}
      {pX : Xi ⟶ S.obj ↑i} {pY : Yi ⟶ S.obj ↑i} {aX : X ⟶ Xi} {aY : Y ⟶ Yi},
      IsPullback uX pX πX (g ↑i) → IsPullback uY pY πY (g ↑i) →
      IsPullback aX ρX pX (S.map le_top) → IsPullback aY ρY pY (S.map le_top) →
      aX ≫ uX = tX → aY ≫ uY = tY →
      ∃ fi : Xi ⟶ Yi, fi ≫ pY = pX ∧ IsPullback aX f fi aY := by
  let hc := Tower.cartesian_const (I := WithTop I) πX
  let T := Tower.pb hc.natural hg
  have hs := hc.pb_snd hg
  have : T.Good := hs.good_of_qcqs (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  -- Unlike a coordinate-only spreading statement, `descends` retains the apex equation.
  let b := sx.isoPullback.inv ≫ f ≫ tY
  have hb : b ≫ πY = pullback.snd πX (g ⊤) ≫ g ⊤ := by
    simp only [b, Category.assoc, sy.w, ← Category.assoc f, hf, sx.isoPullback_inv_snd_assoc]
  have hd := (Tower.cartesian_const (I := WithTop I) πY).descends
    (fun _ ↦ inferInstance) (hs.natural.comp hg) b hb
  filter_upwards [tendsto_coe_stages.eventually hd] with i hi
  intro Xi Yi uX uY pX pY aX aY sxi syi cx cy hx hy
  have h : (i : WithTop I) ≤ ⊤ := le_top
  obtain ⟨m, hm, he⟩ := hi
  change m ≫ πY = pullback.snd πX (g ↑i) ≫ g ↑i at hm
  change T.map h ≫ m = b ≫ 𝟙 Y₀ at he
  rw [Category.comp_id] at he
  have ha : aX ≫ sxi.isoPullback.hom = sx.isoPullback.hom ≫ T.map h := by
    have hfst : T.map h ≫ pullback.fst πX (g ↑i) = pullback.fst πX (g ⊤) ≫ 𝟙 _ :=
      Tower.natural_pb_fst hc.natural hg h
    have hsnd : T.map h ≫ pullback.snd πX (g ↑i) = pullback.snd πX (g ⊤) ≫ S.map h :=
      hs.w h
    apply pullback.hom_ext
    · rw [Category.assoc, sxi.isoPullback_hom_fst, hx, Category.assoc, hfst, Category.comp_id,
        sx.isoPullback_hom_fst]
    · rw [Category.assoc, sxi.isoPullback_hom_snd, cx.w, Category.assoc, hsnd,
        ← Category.assoc, sx.isoPullback_hom_snd]
  obtain ⟨fi, hfi, hp⟩ := syi.exists_lift (sxi.isoPullback.hom ≫ m) pX
    (by rw [Category.assoc, hm, ← Category.assoc, sxi.isoPullback_hom_snd])
  have e : aX ≫ fi = f ≫ aY := by
    apply syi.hom_ext
    · rw [Category.assoc, hfi, ← Category.assoc, ha, Category.assoc, he, Category.assoc f, hy]
      exact sx.isoPullback.hom_inv_id_assoc _
    · rw [Category.assoc, hp, cx.w, Category.assoc, cy.w, ← Category.assoc f, hf]
  refine ⟨fi, hp, IsPullback.of_bot ?_ e cy⟩
  rw [hf, hp]
  exact cx

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Supply the geometric comparison for any chosen intermediate pullback. -/
theorem field_stage_comparison {F : IntermediateField ℚ ℂ} [NumberField F] (h : K ≤ F)
    {X₀ X XF : Scheme.{0}} {π : X₀ ⟶ Sp K} {ρ : X ⟶ Sp qbar} {t : X ⟶ X₀}
    {u : XF ⟶ X₀} {p : XF ⟶ Sp F}
    (sx : IsPullback t ρ π (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
    (sF : IsPullback u p π (Sp.map (IntermediateField.inclusion h).toRingHom)) :
    ∃ a : X ⟶ XF,
      IsPullback a ρ p (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
      a ≫ u = t := by
  have e : Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom ≫
      Sp.map (IntermediateField.inclusion h).toRingHom =
      Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom := (Sp.map_comp ..).symm
  rw [← e] at sx
  exact ⟨_, sx.of_right' sF, sF.lift_fst ..⟩

section Arrow
variable {X₀ Y₀ X Y : Scheme.{0}} {πX : X₀ ⟶ Sp K} {πY : Y₀ ⟶ Sp K}
  [QuasiCompact πX] [QuasiSeparated πX] [LocallyOfFinitePresentation πY]
  {tX : X ⟶ X₀} {tY : Y ⟶ Y₀} {ρX : X ⟶ Sp qbar} {ρY : Y ⟶ Sp qbar}
  (sx : IsPullback tX ρX πX (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
  (sy : IsPullback tY ρY πY (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
  (f : X ⟶ Y) (hf : f ≫ ρY = ρX)

include sx sy hf

/-- For every sufficiently large number field, use *any* two specified base changes
of the original models and compatible geometric comparisons. The descended arrow
is unique; no freeness or pointwise description of the arrow is required. -/
theorem descend_arrow_to_models :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F)
        {XF YF : Scheme.{0}} {uX : XF ⟶ X₀} {uY : YF ⟶ Y₀}
        {pX : XF ⟶ Sp F} {pY : YF ⟶ Sp F} {aX : X ⟶ XF} {aY : Y ⟶ YF},
        IsPullback uX pX πX (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) →
        IsPullback uY pY πY (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) →
        IsPullback aX ρX pX (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        IsPullback aY ρY pY (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        aX ≫ uX = tX → aY ≫ uY = tY →
        ∃! fF : XF ⟶ YF, fF ≫ pY = pX ∧ aX ≫ fF = f ≫ aY ∧ IsPullback aX f fF aY := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp (spread_arrow_over_base (FieldStage.natural K) sx sy f hf)
  refine ⟨i.field, i.nf, i.le, ?_⟩
  intro F hF hLF XF YF uX uY pX pY aX aY sXF sYF cx cy hx hy
  obtain ⟨fF, hp, sq⟩ := hi ⟨F, hF, i.le.trans hLF⟩ hLF sXF sYF cx cy hx hy
  refine ⟨fF, ⟨hp, sq.w, sq⟩, ?_⟩
  intro g hg
  exact field_base_cancel _ cx g fF (hg.2.1.trans sq.w.symm)

/-- The unbundled version: construct both stage models, both geometric
comparisons and the arrow, with all five cartesian squares. -/
theorem descend_arrow :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F),
        ∃ (XF : Scheme.{0}) (uX : XF ⟶ X₀) (pX : XF ⟶ Sp F) (aX : X ⟶ XF)
          (YF : Scheme.{0}) (uY : YF ⟶ Y₀) (pY : YF ⟶ Sp F) (aY : Y ⟶ YF) (fF : XF ⟶ YF),
          IsPullback uX pX πX (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) ∧
          IsPullback uY pY πY (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) ∧
          IsPullback aX ρX pX (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
          IsPullback aY ρY pY (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
          aX ≫ uX = tX ∧ aY ≫ uY = tY ∧ fF ≫ pY = pX ∧ aX ≫ fF = f ≫ aY ∧
          IsPullback aX f fF aY := by
  obtain ⟨L, hL, h, hd⟩ := descend_arrow_to_models sx sy f hf
  refine ⟨L, hL, h, ?_⟩
  intro F hF hLF
  let g := Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom
  have sXF := IsPullback.of_hasPullback πX g
  have sYF := IsPullback.of_hasPullback πY g
  obtain ⟨aX, cx, hx⟩ := field_stage_comparison (h.trans hLF) sx sXF
  obtain ⟨aY, cy, hy⟩ := field_stage_comparison (h.trans hLF) sy sYF
  obtain ⟨fF, hfF, _⟩ := hd F hLF sXF sYF cx cy hx hy
  exact ⟨_, _, _, aX, _, _, _, aY, fF, sXF, sYF, cx, cy, hx, hy, hfF⟩

end Arrow

#print axioms spread_arrow_over_base
#print axioms field_stage_comparison
#print axioms descend_arrow_to_models
#print axioms descend_arrow
end
end Positive.Whole
