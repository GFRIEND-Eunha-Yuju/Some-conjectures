import Mathlib
import CechEffective

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Positive

theorem ret_desc_section {T Y : Scheme.{0}} (p : T ⟶ Y) [EffectiveEpi p]
    (x : Γ(T, ⊤)) (h : (pullback.fst p p).appTop x = (pullback.snd p p).appTop x) :
    ∃ y : Γ(Y, ⊤), p.appTop y = x := by
  let R := CommRingCat.of (Polynomial ℤ)
  let φ : R ⟶ Γ(T, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)
  let g : T ⟶ Spec R := ΓSpec.adjunction.homEquiv T (op R) φ.op
  have hx : φ (Polynomial.X : Polynomial ℤ) = x := by
    change Polynomial.eval₂RingHom (Int.castRingHom _) x Polynomial.X = x
    simp
  have he : φ ≫ (pullback.fst p p).appTop = φ ≫ (pullback.snd p p).appTop := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · change (pullback.fst p p).appTop (φ (Polynomial.X : Polynomial ℤ)) =
        (pullback.snd p p).appTop (φ (Polynomial.X : Polynomial ℤ))
      rwa [hx]
  have hc : pullback.fst p p ≫ g = pullback.snd p p ≫ g := by
    change pullback.fst p p ≫ (T.toSpecΓ ≫ Spec.map φ) =
      pullback.snd p p ≫ (T.toSpecΓ ≫ Spec.map φ)
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
      ← Category.assoc (pullback.snd p p), Scheme.toSpecΓ_naturality, Category.assoc,
      ← Spec.map_comp, he]
  obtain ⟨l, hl, _⟩ := Bridge434.Cech.desc_existsUnique p g hc
  have hd : (Scheme.ΓSpecIso R).inv ≫ l.appTop ≫ p.appTop = φ := by
    rw [← Scheme.Hom.comp_appTop, hl]
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  refine ⟨l.appTop ((Scheme.ΓSpecIso R).inv (Polynomial.X : Polynomial ℤ)), ?_⟩
  exact (congrArg (fun f : R ⟶ Γ(T, ⊤) => f (Polynomial.X : Polynomial ℤ)) hd).trans hx

end Positive
