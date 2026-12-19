import WholeOpenDescent
import WholeArrowDescent
import WholeWindowReflection
import WholeActionBase

/-! # Descent of an invariant open patch and its dominant arrow

First spread the open, then spread the arrow from that open. The second
field bound works for arbitrary compatible models over all later fields.
The open and arrow are independent of the action on the chosen model. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

/-- Factor the prescribed geometric comparisons through a smaller stage,
without replacing the later model by a chosen pullback. -/
private theorem patch_stage_factor {K L F : IntermediateField ℚ ℂ}
    [NumberField L] [NumberField F] (h : K ≤ L) (k : L ≤ F)
    {X₀ XL XF X : Scheme.{0}} {π : X₀ ⟶ Sp K} {pL : XL ⟶ Sp L} {pF : XF ⟶ Sp F}
    {ρ : X ⟶ Sp qbar} {uL : XL ⟶ X₀} {uF : XF ⟶ X₀} {aL : X ⟶ XL} {aF : X ⟶ XF}
    (sL : IsPullback uL pL π (Sp.map (IntermediateField.inclusion h).toRingHom))
    (sF : IsPullback uF pF π (Sp.map (IntermediateField.inclusion (h.trans k)).toRingHom))
    (cL : IsPullback aL ρ pL (Sp.map (IntermediateField.inclusion (nf_le_qbar L)).toRingHom))
    (cF : IsPullback aF ρ pF (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom))
    (e : aF ≫ uF = aL ≫ uL) :
    ∃ v : XF ⟶ XL, IsPullback v pF pL (Sp.map (IntermediateField.inclusion k).toRingHom) ∧
      aF ≫ v = aL := by
  let r := Sp.map (IntermediateField.inclusion k).toRingHom
  have st : IsPullback uF pF π (r ≫ Sp.map (IntermediateField.inclusion h).toRingHom) := by
    unfold r
    rw [← Sp.map_comp]
    exact sF
  obtain ⟨v, hv, hp⟩ := sL.exists_lift uF (pF ≫ r) (by rw [Category.assoc, st.w])
  refine ⟨v, IsPullback.of_right (by rw [hv]; exact st) hp sL, sL.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hv, e]
  · rw [Category.assoc, hp, ← Category.assoc, cF.w, Category.assoc, cL.w]
    unfold r
    rw [← Sp.map_comp]
    rfl

namespace AtlasAction

/-- Equivariance to the original model implies equivariance to its specified
base change: the missing coordinate is fixed by the geometric action. -/
theorem equivariant_to_stage {S B B' B'' X₀ XF X : Scheme.{0}} {D : Atlas S}
    {d₀ : X₀ ⟶ D.U} {d : X ⟶ D.U} {π : X₀ ⟶ B} {p : XF ⟶ B'} {ρ : X ⟶ B''}
    {u : XF ⟶ X₀} {a : X ⟶ XF} {t : X ⟶ X₀} {r : B' ⟶ B} {s : B'' ⟶ B'} {w : B'' ⟶ B}
    {A : AtlasAction D d₀ π} {C : AtlasAction D d ρ}
    (hC : (C.compBase w).Equivariant A t) (sf : IsPullback u p π r)
    (ha : a ≫ p = ρ ≫ s) (ht : a ≫ u = t) :
    (C.compBase s).Equivariant (A.baseChange sf) a := by
  intro P z x y hxy
  apply (A.carries_baseChange_iff sf).mpr
  constructor
  · rw [Category.assoc, Category.assoc, ht]
    exact hC hxy
  · rw [Category.assoc, Category.assoc, ha, ← Category.assoc, (C.ends hxy).2.2, Category.assoc]

/-- Reflect both action conditions using the actual comparison of open
immersions; no transport of the geometric arrow across an equality is required. -/
theorem reflect_patch_of_field {K L : Type} [Field K] [Field L] {i : K →+* L}
    {S X X' Y Y' : Scheme.{0}} {D : Atlas S} {d : X ⟶ D.U} {d' : X' ⟶ D.U}
    {p : X ⟶ Sp K} {ρ : X' ⟶ Sp L} {B : AtlasAction D d p} {C : AtlasAction D d' ρ}
    {a : X' ⟶ X} {v : Y' ⟶ Y} {U : X'.Opens} {V : X.Opens}
    {b : U.toScheme ⟶ V.toScheme} {g : U.toScheme ⟶ Y'} {f : V.toScheme ⟶ Y}
    (sq : IsPullback a ρ p (Sp.map i)) (hc : (C.compBase (Sp.map i)).Equivariant B a)
    (e : a ⁻¹ᵁ V = U) (sb : IsPullback b U.ι V.ι a) (eg : b ≫ f = g ≫ v)
    (hs : C.Saturated U) (hg : C.Invariant U g) : B.Saturated V ∧ B.Invariant V f := by
  subst U
  have hb : b = a ∣_ V := (cancel_mono V.ι).mp (sb.w.trans (morphismRestrict_ι a V).symm)
  rw [hb] at eg
  exact ⟨(saturated_iff_of_field (C := C) sq hc V).mp hs,
    invariant_of_field (C := C) sq hc eg hg⟩

end AtlasAction

section Patch
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {X₀ Y₀ X Y : Scheme.{0}} {πX : X₀ ⟶ Sp K} {πY : Y₀ ⟶ Sp K}
  [QuasiCompact πX] [QuasiSeparated πX] [LocallyOfFiniteType πX] [LocallyOfFiniteType πY]
  {tX : X ⟶ X₀} {tY : Y ⟶ Y₀} {ρX : X ⟶ Sp qbar} {ρY : Y ⟶ Sp qbar}
  (sx : IsPullback tX ρX πX (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))
  (sy : IsPullback tY ρY πY (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom))

include sx sy

/-- One field bound for the open and the arrow, with the original domain
`U` in both comparison squares. No action or dominance hypothesis is needed. -/
theorem descend_open_arrow_to_models (U : X.Opens) (g : U.toScheme ⟶ Y)
    (eg : g ≫ ρY = U.ι ≫ ρX) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hMF : M ≤ F)
        {XF YF : Scheme.{0}} {uX : XF ⟶ X₀} {uY : YF ⟶ Y₀}
        {pX : XF ⟶ Sp F} {pY : YF ⟶ Sp F} {aX : X ⟶ XF} {aY : Y ⟶ YF},
        IsPullback uX pX πX (Sp.map (IntermediateField.inclusion (h.trans hMF)).toRingHom) →
        IsPullback uY pY πY (Sp.map (IntermediateField.inclusion (h.trans hMF)).toRingHom) →
        IsPullback aX ρX pX (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        IsPullback aY ρY pY (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        aX ≫ uX = tX → aY ≫ uY = tY →
        ∃ (UF : XF.Opens) (gF : UF.toScheme ⟶ YF) (b : U.toScheme ⟶ UF.toScheme),
          aX ⁻¹ᵁ UF = U ∧ gF ≫ pY = UF.ι ≫ pX ∧ IsPullback b U.ι UF.ι aX ∧
          b ≫ gF = g ≫ aY ∧ IsPullback b g gF aY := by
  have hU : IsCompact (U : Set X) := by
    have : LocallyOfFiniteType ρX := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sx inferInstance
    have : QuasiCompact ρX := MorphismProperty.of_isPullback (P := @QuasiCompact) sx inferInstance
    have := LocallyOfFiniteType.isLocallyNoetherian ρX
    have := QuasiCompact.compactSpace_of_compactSpace ρX
    have : AlgebraicGeometry.IsNoetherian X := .mk
    exact TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨L, hL, hKL, ho⟩ := descend_qc_open_model sx U hU
  obtain ⟨XL, uL, pL, aL, UL, sL, cL, eL, _, eU, bL, sbL⟩ := ho L le_rfl
  have syL := IsPullback.of_hasPullback πY (Sp.map (IntermediateField.inclusion hKL).toRingHom)
  obtain ⟨yL, cyL, eyL⟩ := field_stage_comparison hKL sy syL
  have : LocallyOfFiniteType pL := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sL inferInstance
  have : QuasiCompact pL := MorphismProperty.of_isPullback (P := @QuasiCompact) sL inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian pL
  obtain ⟨M, hM, hLM, hd⟩ := descend_arrow_to_models (sbL.paste_vert cL) cyL g eg
  refine ⟨M, hM, hKL.trans hLM, ?_⟩
  intro F hF hMF XF YF uX uY pX pY aX aY sX sY cX cY ex ey
  obtain ⟨vX, svX, evX⟩ := patch_stage_factor hKL (hLM.trans hMF) sL sX cL cX (ex.trans eL.symm)
  obtain ⟨vY, svY, evY⟩ := patch_stage_factor hKL (hLM.trans hMF) syL sY cyL cY (ey.trans eyL.symm)
  let UF := vX ⁻¹ᵁ UL
  have eu : aX ⁻¹ᵁ UF = U := by
    unfold UF
    rw [← Scheme.Hom.comp_preimage, evX, eU]
  have su := isPullback_morphismRestrict vX UL
  obtain ⟨b, eb, eb'⟩ := su.exists_lift bL (U.ι ≫ aX) (by rw [Category.assoc, evX, sbL.w])
  have sb : IsPullback b U.ι UF.ι aX :=
    IsPullback.of_right (by rw [eb, evX]; exact sbL) eb' su
  obtain ⟨gF, ⟨egF, eqF, sgF⟩, _⟩ := hd F hMF (su.paste_vert svX) svY (sb.paste_vert cX) cY eb evY
  exact ⟨UF, gF, b, eu, egF, sb, eqF, sgF⟩

/-- Descend a nonempty saturated patch and its dominant invariant arrow.
The *same* witnesses work both for the action induced by `A` and for every
supplied action to which the geometric comparison is equivariant. -/
theorem descend_patch_to_models {S : Scheme.{0}} {D : Atlas S} {d₀ : X₀ ⟶ D.U} {d : X ⟶ D.U}
    {A : AtlasAction D d₀ πX} {C : AtlasAction D d ρX}
    (hC : (C.compBase (Sp.map (IntermediateField.inclusion (nf_le_qbar K)).toRingHom)).Equivariant A tX)
    (U : X.Opens) (hne : (U : Set X).Nonempty) (hs : C.Saturated U)
    (g : U.toScheme ⟶ Y) [IsDominant g] (hg : C.Invariant U g) (eg : g ≫ ρY = U.ι ≫ ρX) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hMF : M ≤ F)
        {XF YF : Scheme.{0}} {uX : XF ⟶ X₀} {uY : YF ⟶ Y₀}
        {pX : XF ⟶ Sp F} {pY : YF ⟶ Sp F} {aX : X ⟶ XF} {aY : Y ⟶ YF}
        (sX : IsPullback uX pX πX (Sp.map (IntermediateField.inclusion (h.trans hMF)).toRingHom)),
        IsPullback uY pY πY (Sp.map (IntermediateField.inclusion (h.trans hMF)).toRingHom) →
        IsPullback aX ρX pX (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        IsPullback aY ρY pY (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) →
        aX ≫ uX = tX → aY ≫ uY = tY →
        ∃ (UF : XF.Opens) (gF : UF.toScheme ⟶ YF) (b : U.toScheme ⟶ UF.toScheme),
          (UF : Set XF).Nonempty ∧ aX ⁻¹ᵁ UF = U ∧ IsDominant gF ∧ gF ≫ pY = UF.ι ≫ pX ∧
          IsPullback b U.ι UF.ι aX ∧ b ≫ gF = g ≫ aY ∧ IsPullback b g gF aY ∧
          (A.baseChange sX).Saturated UF ∧ (A.baseChange sX).Invariant UF gF ∧
          ∀ {dF : XF ⟶ D.U} (B : AtlasAction D dF pX),
            (C.compBase (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom)).Equivariant B aX →
            B.Saturated UF ∧ B.Invariant UF gF := by
  obtain ⟨M, hM, h, hd⟩ := descend_open_arrow_to_models sx sy U g eg
  refine ⟨M, hM, h, ?_⟩
  intro F hF hMF XF YF uX uY pX pY aX aY sX sY cX cY ex ey
  obtain ⟨UF, gF, b, eu, ep, sb, ec, sg⟩ := hd F hMF sX sY cX cY ex ey
  have hn : (UF : Set XF).Nonempty := by
    rw [← eu] at hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨aX x, hx⟩
  have hdF : IsDominant gF := by
    have : Surjective aY := MorphismProperty.of_isPullback (P := @Surjective) cY.flip
      (field_fpqc (IntermediateField.inclusion (nf_le_qbar F)).toRingHom).2.1
    have : IsDominant aY := ⟨aY.surjective.denseRange⟩
    have : IsDominant (b ≫ gF) := by rw [ec]; infer_instance
    exact IsDominant.of_comp b gF
  have hB : (C.compBase (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom)).Equivariant
      (A.baseChange sX) aX := AtlasAction.equivariant_to_stage hC sX cX.w ex
  obtain ⟨hsF, hgF⟩ := AtlasAction.reflect_patch_of_field cX hB eu sb ec hs hg
  exact ⟨UF, gF, b, hn, eu, hdF, ep, sb, ec, sg, hsF, hgF,
    fun _ hq => AtlasAction.reflect_patch_of_field cX hq eu sb ec hs hg⟩

end Patch

#print axioms AtlasAction.equivariant_to_stage
#print axioms AtlasAction.reflect_patch_of_field
#print axioms descend_open_arrow_to_models
#print axioms descend_patch_to_models
end
end Positive.Whole
