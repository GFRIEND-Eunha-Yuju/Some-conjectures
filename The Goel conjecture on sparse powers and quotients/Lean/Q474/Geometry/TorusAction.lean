import Q474.Geometry.OneParameter
import Mathlib.Algebra.Group.Units.Hom

/-! One-parameter subgroups stabilizing a Laurent zero locus. -/

namespace Q474.Geometry

variable {K κ : Type*} [Field K] [Fintype κ]

noncomputable def torusCharacter (x : κ → Kˣ) (u : κ → ℤ) : K :=
  ∏ j, (x j : K) ^ u j

omit [Fintype κ] in
private theorem char_product (v u : κ → ℤ) (t : Kˣ) (x : κ → Kˣ)
    (s : Finset κ) :
    (∏ j ∈ s, ((t ^ v j * x j : Kˣ) : K) ^ u j) =
    (t : K) ^ (∑ j ∈ s, v j * u j) * (∏ j ∈ s, (x j : K) ^ u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
      ih, Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow,
      zpow_add₀ t.ne_zero, zpow_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem torusCharacter_translate (v : κ → ℤ) (t : Kˣ) (x : κ → Kˣ) :
    torusCharacter (fun j => t ^ v j * x j) =
      (fun u => (t : K) ^ (∑ j, v j * u j) * torusCharacter x u) := by
  funext u
  exact char_product v u t x Finset.univ

def torusZeros (I : Submodule K ((κ → ℤ) →₀ K)) : Set (κ → Kˣ) :=
  {x | ∀ p ∈ I, Finsupp.linearCombination K (torusCharacter x) p = 0}

set_option maxHeartbeats 1200000 in
theorem torusZeros_stable [CharZero K]
    (v : κ → ℤ) (I : Submodule K ((κ → ℤ) →₀ K))
    (h : ∀ p ∈ I, diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ I)
    (t : Kˣ) (x : κ → Kˣ) (hx : x ∈ torusZeros I) :
    (fun j => t ^ v j * x j) ∈ torusZeros I := by
  intro p hp
  rw [torusCharacter_translate]
  exact translate_common_zero (K := K) (ι := κ → ℤ) (fun u => ∑ j, v j * u j) I h
    (torusCharacter x) hx (t : K) p hp

theorem torusZeros_stable_iff [CharZero K]
    (v : κ → ℤ) (I : Submodule K ((κ → ℤ) →₀ K))
    (h : ∀ p ∈ I, diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ I)
    (t : Kˣ) (x : κ → Kˣ) :
    (fun j => t ^ v j * x j) ∈ torusZeros I ↔ x ∈ torusZeros I := by
  refine ⟨fun hx => ?_, torusZeros_stable v I h t x⟩
  have back := torusZeros_stable v I h t⁻¹ _ hx
  simpa only [inv_zpow, inv_mul_cancel_left] using back

end Q474.Geometry
