import Mathlib
import Q476.GeomProjection
import Q476.GeomFunctionField
import Q476.GeomFinitePowers

/-!
# Q476. Slopes of the bigraded Hilbert function of a curve

Fix a sufficiently large degree in the omitted factor. The rank comparison
at that degree preserves a bounded error in the visible degree. A scalar
factor is constant in its degree and has slope zero.
-/

namespace Q476.GeomPairSlope

open GeomProjection GeomFunctionField GeomFinitePowers GeomFaces
open scoped Pointwise

/-- An eventual linear estimate with a bounded remainder. -/
def HasSlope (U : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    d * n - C ≤ (U n : ℝ) ∧ (U n : ℝ) ≤ d * n + C

theorem HasSlope.of_affine {U : ℕ → ℕ} {d : ℝ} (a : ℝ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → (U n : ℝ) = d * n + a) : HasSlope U d := by
  refine ⟨|a|, N, ?_⟩
  intro n hn
  rw [h n hn]
  constructor
  · linarith only [neg_abs_le a]
  · linarith only [le_abs_self a]

theorem HasSlope.mono {U W : ℕ → ℕ} {d e : ℝ}
    (hu : HasSlope U d) (hw : HasSlope W e)
    (bound : ∃ N : ℕ, ∀ n, N ≤ n → U n ≤ W n) : d ≤ e := by
  obtain ⟨C, P, hP⟩ := hu
  obtain ⟨D, Q, hQ⟩ := hw
  obtain ⟨N, hN⟩ := bound
  by_contra! hgt
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + D) / (d - e))
  let n := m + P + Q + N
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (by unfold n; omega)
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hgt)).mp (hm.trans_le hmn)
  have hle : (U n : ℝ) ≤ W n := Nat.cast_le.mpr (hN n (by unfold n; omega))
  linarith only [hlarge, hle, (hP n (by unfold n; omega)).1, (hQ n (by unfold n; omega)).2]

theorem HasSlope.shift {U : ℕ → ℕ} {d : ℝ} (hu : HasSlope U d) (k : ℕ) :
    HasSlope (fun n => U (n+k)) d := by
  obtain ⟨C, N, hN⟩ := hu
  refine ⟨C + |d * k|, N, ?_⟩
  intro n hn
  obtain ⟨hl, hr⟩ := hN (n+k) (by omega)
  rw [Nat.cast_add] at hl hr
  constructor
  · linarith only [hl, neg_abs_le (d * (k : ℝ))]
  · linarith only [hr, le_abs_self (d * (k : ℝ))]

theorem HasSlope.scale {U : ℕ → ℕ} {d : ℝ} (hu : HasSlope U d) (r : ℕ) :
    HasSlope (fun n => r * U n) ((r : ℝ) * d) := by
  obtain ⟨C, N, hN⟩ := hu
  refine ⟨r * C, N, ?_⟩
  intro n hn
  obtain ⟨hl, hr⟩ := hN n hn
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r)
  have h₂ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) r)
  simpa only [Nat.cast_mul, mul_sub, mul_add, mul_assoc] using And.intro h₁ h₂

theorem slope_of_face {U : ℕ → ℕ} {W : ℕ → ℕ → ℕ} {r : ℕ}
    (bounds : FaceBounds U W r) {d e : ℝ} (hu : HasSlope U d) (M : ℕ)
    (hw : ∀ t, M ≤ t → HasSlope (W t) e) : e = (r : ℝ) * d := by
  obtain ⟨t, k, N, ht, h⟩ := bounds M
  apply le_antisymm
  · exact (hw t ht).mono ((hu.shift k).scale r) ⟨N, fun n hn => (h n hn).2⟩
  · exact (hu.scale r).mono (hw t ht) ⟨N, fun n hn => (h n hn).1⟩

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def Affine (A B : Submodule K E) (D₀ D₁ c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    (Module.finrank K ↥(A ^ m * B ^ n) : ℝ) = D₀ * m + D₁ * n + c

variable {A B : Submodule K E} {D₀ D₁ c d : ℝ}

theorem Affine.swap (h : Affine A B D₀ D₁ c) : Affine B A D₁ D₀ c := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro m n hm hn
  rw [mul_comm (B ^ m) (A ^ n), hN n m hn hm, add_comm (D₀ * n)]

theorem Affine.left_scalar (h : Affine A B D₀ D₁ c) (hA : A = 1) : D₀ = 0 := by
  obtain ⟨N, hN⟩ := h
  have h₁ := hN N N le_rfl le_rfl
  have h₂ := hN (N+1) N (by omega) le_rfl
  rw [hA, one_pow, one_mul] at h₁ h₂
  push_cast at h₂
  linarith only [h₁, h₂]

theorem Affine.right_scalar (h : Affine A B D₀ D₁ c) (hB : B = 1) : D₁ = 0 :=
  h.swap.left_scalar hB

variable [FiniteDimensional K A] [FiniteDimensional K B]

theorem Affine.left [FiniteDimensional (functionField A) E]
    (h : Affine A B D₀ D₁ c) (hA : (1 : E) ∈ A) (hB : (1 : E) ∈ B)
    (gen : functionField (A * B) = ⊤)
    (base : HasSlope (fun n : ℕ => Module.finrank K ↥(A ^ n)) d) :
    D₀ = (Module.finrank (functionField A) E : ℝ) * d := by
  letI : ∀ n : ℕ, FiniteDimensional K ↥(A ^ n) := finite_pow A
  letI : ∀ n : ℕ, FiniteDimensional K ↥(B ^ n) := finite_pow B
  obtain ⟨N, hN⟩ := h
  refine slope_of_face (projection_of_products A B hA hB (generates_of_top A B gen))
    base N ?_
  intro t ht
  apply HasSlope.of_affine (D₁ * t + c) N
  intro n hn
  exact (hN n t hn ht).trans (add_assoc _ _ _)

theorem Affine.right [FiniteDimensional (functionField B) E]
    (h : Affine A B D₀ D₁ c) (hA : (1 : E) ∈ A) (hB : (1 : E) ∈ B)
    (gen : functionField (A * B) = ⊤)
    (base : HasSlope (fun n : ℕ => Module.finrank K ↥(B ^ n)) d) :
    D₁ = (Module.finrank (functionField B) E : ℝ) * d :=
  h.swap.left hB hA (by rw [mul_comm B A]; exact gen) base

end Q476.GeomPairSlope
