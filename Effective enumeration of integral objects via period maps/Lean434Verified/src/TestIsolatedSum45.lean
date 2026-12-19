import TestIsolated44Rank
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44

section Glue
variable {P X Y Z R T : Scheme.{0}}

theorem identity_extension (q : Y ⟶ X) [IsFinite q] [Etale q] [Surjective q] (Z : Scheme.{0}) :
    IsFinite (coprod.map q (𝟙 Z)) ∧ Etale (coprod.map q (𝟙 Z)) ∧ Surjective (coprod.map q (𝟙 Z)) ∧
    IsPullback q coprod.inl coprod.inl (coprod.map q (𝟙 Z)) ∧
    IsPullback (𝟙 Z) coprod.inr coprod.inr (coprod.map q (𝟙 Z)) := by
  exact ⟨IsZariskiLocalAtTarget.coprodMap (P := @IsFinite) _ _ inferInstance inferInstance,
    IsZariskiLocalAtTarget.coprodMap (P := @Etale) _ _ inferInstance inferInstance,
    IsZariskiLocalAtTarget.coprodMap (P := @Surjective) _ _ inferInstance inferInstance,
    isPullback_inl_inl_coprodMap _ _,isPullback_inr_inr_coprodMap _ _⟩

/-- The pullback of the extended cover along an extended leg is exactly the
old pullback plus the zero-dimensional arrow summand. No extra sheet above
any point of the positive part. -/
theorem sum_square {a : P ⟶ R} {b : P ⟶ Y} {s : R ⟶ X} {q : Y ⟶ X}
    (h : IsPullback a b s q) (u : T ⟶ Z) :
    IsPullback (coprod.map a (𝟙 T)) (coprod.map b u) (coprod.map s u) (coprod.map q (𝟙 Z)) := by
  let S := coprod.map s u
  let Q := coprod.map q (𝟙 Z)
  let l : P ⟶ pullback S Q := pullback.lift (a ≫ coprod.inl) (b ≫ coprod.inl)
    (by unfold S Q; rw [Category.assoc,Category.assoc,coprod.inl_map,coprod.inl_map,← Category.assoc,← Category.assoc,h.w])
  let r : T ⟶ pullback S Q := pullback.lift coprod.inr (u ≫ coprod.inr) (by simp [S,Q])
  have hl : IsPullback l a (pullback.fst S Q) coprod.inl := by
    refine .of_right ?_ (pullback.lift_fst ..) (IsPullback.of_hasPullback S Q).flip
    rw [show l ≫ pullback.snd S Q = _ from pullback.lift_snd ..,
      show coprod.inl ≫ S = _ from coprod.inl_map ..]
    exact h.flip.paste_horiz (isPullback_inl_inl_coprodMap q (𝟙 Z)).flip
  have hr : IsPullback r (𝟙 T) (pullback.fst S Q) coprod.inr := by
    refine .of_right ?_ (by simp [r]) (IsPullback.of_hasPullback S Q).flip
    rw [show r ≫ pullback.snd S Q = _ from pullback.lift_snd ..,
      show coprod.inr ≫ S = _ from coprod.inr_map ..]
    have H : IsPullback u (𝟙 T) (𝟙 Z) u := .of_vert_isIso ⟨by simp⟩
    exact H.paste_horiz (isPullback_inr_inr_coprodMap q (𝟙 Z)).flip
  obtain ⟨hc⟩ := ((BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod R T)) (BinaryCofan.mk l r) a (𝟙 T)
    (pullback.fst S Q) hl.w.symm hr.w.symm).mpr ⟨hl,hr⟩
  let e := hc.coconePointUniqueUpToIso (coprodIsCoprod P T)
  have el : l ≫ e.hom = coprod.inl := hc.comp_coconePointUniqueUpToIso_hom _ ⟨.left⟩
  have er : r ≫ e.hom = coprod.inr := hc.comp_coconePointUniqueUpToIso_hom _ ⟨.right⟩
  refine (IsPullback.of_hasPullback S Q).of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_
    (by simp [S]) (by simp [Q])
  · apply BinaryCofan.IsColimit.hom_ext hc
    · change l ≫ _ = l ≫ _
      rw [← Category.assoc l e.hom,el]
      simp [l]
    · change r ≫ _ = r ≫ _
      rw [← Category.assoc r e.hom,er]
      simp [r]
  · apply BinaryCofan.IsColimit.hom_ext hc
    · change l ≫ _ = l ≫ _
      rw [← Category.assoc l e.hom,el]
      simp [l]
    · change r ≫ _ = r ≫ _
      rw [← Category.assoc r e.hom,er]
      simp [r]
end Glue

/-- Over an arbitrary second summand the comparison is the identity on
arrows. Both pullbacks are given by their actual cartesian squares. -/
structure SumCover {X R Y : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X}
    (e : pullback s q ≅ pullback t q) {T Z : Scheme.{0}} (u v : T ⟶ Z) : Prop where
  finite : IsFinite (coprod.map q.hom (𝟙 Z))
  etale : Etale (coprod.map q.hom (𝟙 Z))
  surj : Surjective (coprod.map q.hom (𝟙 Z))
  positive : IsPullback q.hom coprod.inl coprod.inl (coprod.map q.hom (𝟙 Z))
  zero : IsPullback (𝟙 Z) coprod.inr coprod.inr (coprod.map q.hom (𝟙 Z))
  src : IsPullback (coprod.map (pullback.fst s q).hom (𝟙 T))
    (coprod.map (pullback.snd s q).hom u) (coprod.map s.hom u) (coprod.map q.hom (𝟙 Z))
  tgt : IsPullback (coprod.map (pullback.fst t q).hom (𝟙 T))
    (coprod.map (pullback.snd t q).hom v) (coprod.map t.hom v) (coprod.map q.hom (𝟙 Z))
  iso : IsIso (coprod.map e.hom.hom (𝟙 T))
  overArrow : coprod.map e.hom.hom (𝟙 T) ≫ coprod.map (pullback.fst t q).hom (𝟙 T) =
    coprod.map (pullback.fst s q).hom (𝟙 T)

theorem sum_cover {X R Y : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X}
    [IsFinite q.hom] [Etale q.hom] [Surjective q.hom]
    (e : pullback s q ≅ pullback t q) (he : e.hom ≫ pullback.fst t q = pullback.fst s q)
    {T Z : Scheme.{0}} (u v : T ⟶ Z) : SumCover e u v := by
  obtain ⟨hf,het,hs,hp,hz⟩ := identity_extension q.hom Z
  refine ⟨hf,het,hs,hp,hz,sum_square (SFT.pullback_hom s q) u,
    sum_square (SFT.pullback_hom t q) v,?_,?_⟩
  · have : IsIso e.hom.hom := by
      refine ⟨e.inv.hom,?_,?_⟩ <;> rw [← SFT.comp_hom] <;> simp
    infer_instance
  · apply coprod.hom_ext
    · rw [← Category.assoc,coprod.inl_map,Category.assoc,coprod.inl_map,coprod.inl_map,
        ← Category.assoc,← SFT.comp_hom,he]
    · simp

#print axioms sum_cover
end Positive.TheoremSix.Isolated.Frame44
