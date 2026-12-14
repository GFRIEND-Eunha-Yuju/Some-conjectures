import Q474.Geometry.QuotientEuler
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField

/-! Laurent monomials as actual units on a scheme and their specializations. -/

open AlgebraicGeometry CategoryTheory

namespace Q474.Geometry

variable {α κ F : Type} [Fintype α] [Field F] {X : Scheme.{0}}

noncomputable def sectionCharacter (f : α → X.Rawˣ) (a : α → ℤ) : X.Rawˣ :=
  ∏ i, f i ^ a i

theorem sectionCharacter_reg (f : α → X.Rawˣ)
    (hf : ∀ i x, X.RegAt x (f i).val) (a : α → ℤ) (x : X) :
    X.RegAt x (sectionCharacter f a).val := by
  change (sectionCharacter f a).val ∈ X.regAtSubring x
  rw [sectionCharacter, Units.coe_prod]
  apply prod_mem
  intro i _
  cases a i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem (show (f i).val ∈ X.regAtSubring x from hf i x) _
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem (show ((f i)⁻¹).val ∈ X.regAtSubring x from
      Scheme.RegAt.units_inv (s := f i) (hf i x)) _

theorem sectionCharacter_value (f : α → X.Rawˣ) (a : α → ℤ) (z : X.Raw →+* F) :
    z (sectionCharacter f a).val = ∏ i, z (f i).val ^ a i := by
  change ((Units.map z.toMonoidHom (sectionCharacter f a) : Fˣ) : F) = _
  rw [sectionCharacter, map_prod, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

variable [Fintype κ] {L : Submodule ℤ (α → ℤ)}

noncomputable def quotientUnits (e : L ≃ₗ[ℤ] (κ → ℤ)) (f : α → X.Rawˣ) (i : κ) :
    X.Rawˣ := sectionCharacter f (e.symm (Pi.basisFun ℤ κ i)).val

theorem quotientUnits_value (e : L ≃ₗ[ℤ] (κ → ℤ)) (f : α → X.Rawˣ)
    (z : X.Raw →+* F) (i : κ) :
    z (quotientUnits e f i).val =
      projectedCoordinates e (fun j => z (f j).val)
        (fun j => ((f j).isUnit.map z).ne_zero) i := by
  unfold quotientUnits projectedCoordinates projectTorusPoint
  rw [pointOnWeights_value, sectionCharacter_value]
  rfl

end Q474.Geometry
