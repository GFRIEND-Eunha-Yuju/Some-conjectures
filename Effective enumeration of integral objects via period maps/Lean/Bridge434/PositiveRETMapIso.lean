import PositiveRETMapSurj

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Positive

theorem ret_iso {X Y : SchFT ℂ} (f : X ⟶ Y) [Etale f.hom]
    (h : Function.Bijective (fun x : X.ratPt => f.pt x)) : IsIso f.hom := by
  let P : SchFT ℂ := ⟨pullback f.hom f.hom, pullback.fst _ _ ≫ X.π⟩
  let a : P ⟶ X := ⟨pullback.fst _ _, rfl⟩
  let b : P ⟶ X := ⟨pullback.snd f.hom f.hom, by
    change pullback.snd f.hom f.hom ≫ X.π = pullback.fst f.hom f.hom ≫ X.π
    rw [← f.over, pullback.condition_assoc]⟩
  let d : X ⟶ P := ⟨pullback.diagonal f.hom, by
    change pullback.diagonal f.hom ≫ pullback.fst f.hom f.hom ≫ X.π = X.π
    simp⟩
  haveI : IsOpenImmersion d.hom := by
    change IsOpenImmersion (pullback.diagonal f.hom)
    infer_instance
  have hd : IsIso d.hom := by
    apply ret_surj d
    intro z
    have e : a.pt z = b.pt z := by
      apply h.1
      apply Subtype.ext
      apply Scheme.pt.ext
      change (z.val.hom ≫ pullback.fst f.hom f.hom) ≫ f.hom =
        (z.val.hom ≫ pullback.snd f.hom f.hom) ≫ f.hom
      rw [Category.assoc, Category.assoc, pullback.condition]
    refine ⟨a.pt z, Subtype.ext (Scheme.pt.ext ?_)⟩
    have he : z.val.hom ≫ pullback.fst f.hom f.hom =
        z.val.hom ≫ pullback.snd f.hom f.hom :=
      congrArg (fun x : X.ratPt => x.val.hom) e
    change (z.val.hom ≫ pullback.fst f.hom f.hom) ≫ pullback.diagonal f.hom = z.val.hom
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact he
  haveI : Mono f.hom := (pullback.isIso_diagonal_iff f.hom).mp hd
  haveI : IsOpenImmersion f.hom := IsOpenImmersion.of_flat_of_mono f.hom
  exact ret_surj f h.2

end Positive
