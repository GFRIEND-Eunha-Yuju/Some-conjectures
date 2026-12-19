import WholeActionDescent

/-! # Simultaneous descent of a covering and its atlas action

The cover spreads first. After possibly enlarging the field a second time,
its action descends on any further base change, and the projection to a
specified compatible model is equivariant. The comparison with the
prescribed geometric cover remains cartesian on the whole base. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {K L F : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField F]
  {N₀ N NL NF : Scheme.{0}} {π : N₀ ⟶ Sp K} {ρ : N ⟶ Sp qbar}
  {πL : NL ⟶ Sp L} {πF : NF ⟶ Sp F} {uL : NL ⟶ N₀} {uF : NF ⟶ N₀}
  {aL : N ⟶ NL} {aF : N ⟶ NF}

omit [NumberField K] in
/-- The comparison between two prescribed stages is itself cartesian,
with the prescribed geometric projections. -/
theorem field_stage_factor (h : K ≤ L) (l : L ≤ F)
    (sL : IsPullback uL πL π (Sp.map (IntermediateField.inclusion h).toRingHom))
    (sF : IsPullback uF πF π (Sp.map (IntermediateField.inclusion (h.trans l)).toRingHom))
    (cL : IsPullback aL ρ πL (jointBase L)) (cF : IsPullback aF ρ πF (jointBase F))
    (e : aF ≫ uF = aL ≫ uL) :
    ∃ w : NF ⟶ NL, IsPullback w πF πL (Sp.map (IntermediateField.inclusion l).toRingHom) ∧
      w ≫ uL = uF ∧ aF ≫ w = aL := by
  let j := Sp.map (IntermediateField.inclusion l).toRingHom
  have hj : j ≫ Sp.map (IntermediateField.inclusion h).toRingHom =
      Sp.map (IntermediateField.inclusion (h.trans l)).toRingHom := (Sp.map_comp ..).symm
  have hb : jointBase F ≫ j = jointBase L := (Sp.map_comp ..).symm
  rw [← hj] at sF
  obtain ⟨w, hw, hw'⟩ := sL.exists_lift uF (πF ≫ j) (by rw [Category.assoc, sF.w])
  refine ⟨w, IsPullback.of_right ?_ hw' sL, hw, sL.hom_ext ?_ ?_⟩
  · rw [hw]; exact sF
  · rw [Category.assoc, hw, e]
  · rw [Category.assoc, hw', ← Category.assoc, cF.w, Category.assoc, hb, cL.w]

variable {S V : Scheme.{0}} {D : Atlas S} {α : N₀ ⟶ D.U} {a : N ⟶ D.U} {t : N ⟶ N₀}

/-- Descend a whole finite étale surjection, with its genuine action and
its equivariant projection. The field bound is independent of the later
choice of model of the base or its compatible action. -/
theorem descend_equivariant_cover [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact π] [QuasiSeparated π] [LocallyOfFiniteType π]
    (sn : IsPullback t ρ π (jointBase K)) (ha : t ≫ α = a) (C : AtlasAction D a ρ)
    (q : V ⟶ N) [IsFinite q] [Etale q] [Surjective q]
    (A : AtlasAction D (q ≫ a) (q ≫ ρ)) (he : A.Equivariant C q) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (k : K ≤ M),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (m : M ≤ F)
        {NF : Scheme.{0}} {uF : NF ⟶ N₀} {πF : NF ⟶ Sp F} {aF : N ⟶ NF}
        {αF : NF ⟶ D.U} (B : AtlasAction D αF πF),
        IsPullback uF πF π (Sp.map (IntermediateField.inclusion (k.trans m)).toRingHom) →
        IsPullback aF ρ πF (jointBase F) → aF ≫ uF = t → uF ≫ α = αF →
        (C.compBase (jointBase F)).Equivariant B aF →
        ∃ (VF : Scheme.{0}) (qF : VF ⟶ NF) (bF : V ⟶ VF),
          IsPullback bF q qF aF ∧ IsFinite qF ∧ Etale qF ∧ Surjective qF ∧
          ∃! H : AtlasAction D (qF ≫ αF) (qF ≫ πF),
             (A.compBase (jointBase F)).Equivariant H bF ∧ H.Equivariant B qF := by
  obtain ⟨L,hL,k,d⟩ := descend_finite_etale_surjective sn q
  obtain ⟨NL,uL,πL,aL,VL,qL,bL,sL,cL,eL,sq,hq,het,hsur⟩ := d L le_rfl
  have : QuasiCompact πL := MorphismProperty.of_isPullback sL (inferInstanceAs (QuasiCompact π))
  have : QuasiSeparated πL := MorphismProperty.of_isPullback sL (inferInstanceAs (QuasiSeparated π))
  have : LocallyOfFiniteType πL := MorphismProperty.of_isPullback sL
    (inferInstanceAs (LocallyOfFiniteType π))
  have hb : bL ≫ qL ≫ uL ≫ α = q ≫ a := by
    rw [← Category.assoc,sq.w,Category.assoc,← Category.assoc aL,eL,ha]
  obtain ⟨M,hM,l,da⟩ := descend_action (sq.paste_vert cL) hb A
  refine ⟨M,hM,k.trans l,?_⟩
  intro F hF m NF uF πF aF αF B sF cF eF hα hB
  obtain ⟨w,sw,ew,ew'⟩ := field_stage_factor k (l.trans m) sL sF cL cF (eF.trans eL.symm)
  let qF := pullback.snd qL w
  let v := pullback.fst qL w
  have sp : IsPullback v qF qL w := IsPullback.of_hasPullback qL w
  obtain ⟨bF,eb,eb'⟩ := sp.exists_lift bL (q ≫ aF) (by rw [sq.w,Category.assoc,ew'])
  have sb : IsPullback bF q qF aF := by
    apply IsPullback.of_right _ eb' sp
    rw [eb,ew']; exact sq
  have ev : v ≫ qL ≫ uL ≫ α = qF ≫ αF := by
    rw [← Category.assoc,sp.w,Category.assoc,← Category.assoc w,ew,hα]
  have sx := sb.paste_vert cF
  obtain ⟨H,hH,hu⟩ := da F m (sp.paste_vert sw) sx eb ev
  refine ⟨_,qF,bF,sb,inferInstance,inferInstance,inferInstance,H,⟨hH,?_⟩,fun J hJ => hu J hJ.1⟩
  obtain ⟨_,hs,hf⟩ := field_fpqc (IntermediateField.inclusion (nf_le_qbar F)).toRingHom
  have : Surjective bF := MorphismProperty.of_isPullback (P := @Surjective) sx.flip hs
  have : Flat bF := MorphismProperty.of_isPullback (P := @Flat) sx.flip hf
  apply hH.cancel_left
  rw [eb']
  intro P r x y hxy
  simpa only [Category.assoc] using hB (he hxy)

#print axioms field_stage_factor
#print axioms descend_equivariant_cover
end
end Positive.Whole
