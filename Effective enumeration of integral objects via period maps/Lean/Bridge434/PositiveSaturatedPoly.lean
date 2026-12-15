import Mathlib

open AlgebraicGeometry CategoryTheory MvPolynomial


namespace Positive

set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

theorem exists_poly_open {F : Type} [Field F] {X : Scheme.{0}}
    (u : X ⟶ Spec (CommRingCat.of F)) {U : Type} [CommRing U]
    (v : X ⟶ Spec (CommRingCat.of U)) {k : ℕ} (l : Fin k → U)
    (p : MvPolynomial (Fin k) F) :
    ∃ W : X.Opens, ∀ x : Spec (CommRingCat.of F) ⟶ X, x ≫ u = 𝟙 _ →
      (x default ∈ W ↔ aeval (fun j => (Spec.preimage (x ≫ v)).hom (l j)) p ≠ 0) := by
  let c := ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ u.appTop).hom
  let d := ((Scheme.ΓSpecIso (CommRingCat.of U)).inv ≫ v.appTop).hom
  let r : Γ(X, ⊤) := eval₂ c (fun j => d (l j)) p
  refine ⟨X.basicOpen r, ?_⟩
  intro x hx
  let e := (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom
  have hc : e.comp c = algebraMap F F := by
    have h : ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ u.appTop) ≫
        (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
        𝟙 (CommRingCat.of F) := by
      rw [Category.assoc, ← Category.assoc u.appTop, ← Scheme.Hom.comp_appTop,
        hx, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    exact congrArg (fun f : CommRingCat.of F ⟶ CommRingCat.of F => f.hom) h
  have hd : e.comp d = (Spec.preimage (x ≫ v)).hom := by
    have h : ((Scheme.ΓSpecIso (CommRingCat.of U)).inv ≫ v.appTop) ≫
        (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom) =
        Spec.preimage (x ≫ v) := by
      have hn := Scheme.ΓSpecIso_naturality (Spec.preimage (x ≫ v))
      rw [Spec.map_preimage] at hn
      rw [Category.assoc, ← Category.assoc v.appTop, ← Scheme.Hom.comp_appTop,
        hn, Iso.inv_hom_id_assoc]
    exact congrArg (fun f : CommRingCat.of U ⟶ CommRingCat.of F => f.hom) h
  have hr : e r = aeval (fun j => (Spec.preimage (x ≫ v)).hom (l j)) p := by
    change e (eval₂ c (fun j => d (l j)) p) = _
    rw [eval₂_comp_left, hc, aeval_def]
    exact congrArg (fun g : U →+* F => eval₂ (algebraMap F F)
      (fun j => g (l j)) p) hd
  change default ∈ x ⁻¹ᵁ X.basicOpen r ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine', ← hr]
  change (e r ∉ (⊥ : Ideal F)) ↔ e r ≠ 0
  exact not_congr Ideal.mem_bot

#print axioms exists_poly_open
end Positive

