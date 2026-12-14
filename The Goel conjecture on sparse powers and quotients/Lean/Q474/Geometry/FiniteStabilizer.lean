import Q474.Geometry.TorusAction
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Q474.Geometry

variable {K κ : Type*} [Field K] [CharZero K] [Fintype κ]

/-- The coordinatewise translations preserving the Laurent zero set. -/
def torusStabilizer (I : Submodule K ((κ → ℤ) →₀ K)) : Set (κ → Kˣ) :=
  {z | ∀ x : κ → Kˣ, (fun i => z i * x i) ∈ torusZeros I ↔ x ∈ torusZeros I}

private theorem two_unit_injective (b : Kˣ) (hb : (b : K) = 2) :
    Function.Injective (fun n : ℕ => b ^ n) := by
  intro n m h
  have h' := congrArg (fun z : Kˣ => (z : K)) h
  simp only [Units.val_pow_eq_pow_val, hb] at h'
  have he : ((2 ^ n : ℕ) : K) = ((2 ^ m : ℕ) : K) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h'
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
    (Nat.cast_inj.mp he)

private theorem translated_powers_injective (b : Kˣ) (hb : (b : K) = 2)
    (v : κ → ℤ) (hv : v ≠ 0) :
    Function.Injective (fun n : ℕ => fun i => (b ^ n) ^ v i) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro n m he
  have hx : (b ^ n) ^ v i = (b ^ m) ^ v i := congrFun he i
  have heq : (b ^ n) ^ (v i).natAbs = (b ^ m) ^ (v i).natAbs := by
    rcases Int.natAbs_eq (v i) with h | h
    · rw [h, zpow_natCast, zpow_natCast] at hx
      exact hx
    · rw [h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hx
      exact inv_injective hx
  rw [← pow_mul, ← pow_mul] at heq
  exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr hi)
    (two_unit_injective b hb heq)

/-- A finite stabilizer rules out every nonzero integral vector tangent
in logarithmic coordinates, formulated as stability under its Euler operator. -/
theorem finiteStabilizer_no_euler (I : Submodule K ((κ → ℤ) →₀ K))
    (hfin : (torusStabilizer I).Finite) (v : κ → ℤ)
    (h : ∀ p ∈ I, diagonalOperator (fun u => ((∑ j, v j * u j : ℤ) : K)) p ∈ I) :
    v = 0 := by
  by_contra hv
  let b : Kˣ := Units.mk0 2 two_ne_zero
  have hinj := translated_powers_injective b rfl v hv
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro z ⟨n, rfl⟩
  exact torusZeros_stable_iff v I h (b ^ n)

end Q474.Geometry
