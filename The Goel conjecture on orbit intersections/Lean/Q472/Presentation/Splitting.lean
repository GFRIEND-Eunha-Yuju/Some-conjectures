import Mathlib

/-!
# Q472. Splitting the map to free coordinates

The image of an integer matrix has an integral basis, even if its index
in the codomain is infinite. Lifting the identity on the image gives an
additive section. This existence proof supplies a witness for the later
certificate search. It does not compute a basis or enumerate candidates.
-/

namespace Q472.Presentation.Splitting

theorem exists_projection {s r : ℕ} (Y : (Fin s → ℤ) →+ (Fin r → ℤ)) :
    ∃ B : (Fin s → ℤ) →+ (Fin s → ℤ),
      (∀ x, Y (B x) = Y x) ∧ (∀ x, Y x = 0 → B x = 0) := by
  letI : Module.Projective ℤ (LinearMap.range Y.toIntLinearMap) :=
    Module.Projective.of_basis
      (Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) (LinearMap.range Y.toIntLinearMap)).2
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
    Y.toIntLinearMap.rangeRestrict LinearMap.id Y.toIntLinearMap.surjective_rangeRestrict
  refine ⟨(σ.comp Y.toIntLinearMap.rangeRestrict).toAddMonoidHom, ?_, ?_⟩
  · intro x
    have h : Y.toIntLinearMap.rangeRestrict (σ (Y.toIntLinearMap.rangeRestrict x)) =
        Y.toIntLinearMap.rangeRestrict x :=
      DFunLike.congr_fun hσ (Y.toIntLinearMap.rangeRestrict x)
    exact congrArg Subtype.val h
  · intro x hx
    have h : Y.toIntLinearMap.rangeRestrict x = 0 := Subtype.ext hx
    change σ (Y.toIntLinearMap.rangeRestrict x) = 0
    rw [h, map_zero]

end Q472.Presentation.Splitting
