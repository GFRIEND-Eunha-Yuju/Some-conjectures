import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Bridge434.Cech

variable {I : Type} (Y : I → Scheme.{0}) {Ω : Type} [Field Ω]

theorem split_sigma (z : Spec (CommRingCat.of Ω) ⟶ ∐ Y) :
    ∃ i, ∃ y : Spec (CommRingCat.of Ω) ⟶ Y i, y ≫ Sigma.ι Y i = z := by
  obtain ⟨⟨i, x⟩, hx⟩ := (sigmaMk Y).surjective (z default)
  rw [sigmaMk_mk] at hx
  have hr : Set.range z ⊆ Set.range (Sigma.ι Y i) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨x, hx.trans (congrArg z (Subsingleton.elim _ p))⟩
  exact ⟨i, IsOpenImmersion.lift (Sigma.ι Y i) z hr,
    IsOpenImmersion.lift_fac (Sigma.ι Y i) z hr⟩

theorem split_sigma_eq {i j : I} (y : Spec (CommRingCat.of Ω) ⟶ Y i)
    (z : Spec (CommRingCat.of Ω) ⟶ Y j)
    (h : y ≫ Sigma.ι Y i = z ≫ Sigma.ι Y j) : i = j := by
  have he : Sigma.ι Y i (y default) = Sigma.ι Y j (z default) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  exact congrArg Sigma.fst ((sigmaι_eq_iff Y i j _ _).mp he)

end Bridge434.Cech
