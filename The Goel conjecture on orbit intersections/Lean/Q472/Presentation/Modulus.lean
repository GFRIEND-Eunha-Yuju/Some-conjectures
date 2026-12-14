import Mathlib

/-!
# Finite residue states for integral affine orbits

For any positive modulus the next state can be computed on the vector of
least nonnegative representatives. No invertibility of the map is needed.
-/

namespace Q472.Presentation.Modulus

variable {s : ℕ}

/-- Reduce each coordinate, including negative coordinates, modulo D. -/
def reduce (D : ℕ) (hD : 0 < D) (x : Fin s → ℤ) : Fin s → Fin D :=
  fun i => ⟨(x i % (D : ℤ)).toNat, by
    have hpos : 0 < (D : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos (x i) hpos
    omega⟩

/-- Use the nonnegative integer representatives of the finite state. -/
def rep {D : ℕ} (a : Fin s → Fin D) : Fin s → ℤ :=
  fun i => ((a i).val : ℤ)

theorem decompose (D : ℕ) (hD : 0 < D) (x : Fin s → ℤ) :
    ∃ z : Fin s → ℤ, x = rep (reduce D hD x) + D • z := by
  have hpos : 0 < (D : ℤ) := by omega
  refine ⟨fun i => x i / (D : ℤ), ?_⟩
  funext i
  change x i = ((x i % (D : ℤ)).toNat : ℤ) + D • (x i / (D : ℤ))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), nsmul_eq_mul]
  exact (Int.emod_add_mul_ediv (x i) (D : ℤ)).symm

theorem reduce_add (D : ℕ) (hD : 0 < D) (x z : Fin s → ℤ) :
    reduce D hD (x + D • z) = reduce D hD x := by
  funext i
  apply Fin.ext
  change ((x + D • z) i % (D : ℤ)).toNat = (x i % (D : ℤ)).toNat
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.add_emod, Int.mul_emod]
  simp

/-- The finite transition evaluates the same affine map on representatives. -/
theorem affine_step (D : ℕ) (hD : 0 < D)
    (A : (Fin s → ℤ) →+ (Fin s → ℤ)) (b x : Fin s → ℤ) :
    reduce D hD (A x + b) = reduce D hD (A (rep (reduce D hD x)) + b) := by
  obtain ⟨z, hz⟩ := decompose D hD x
  have heq : A x + b = A (rep (reduce D hD x)) + b + D • A z := by
    calc
      A x + b = A (rep (reduce D hD x) + D • z) + b :=
        congrArg (fun y => A y + b) hz
      _ = A (rep (reduce D hD x)) + b + D • A z := by
        rw [map_add, map_nsmul, add_right_comm]
  rw [heq, reduce_add]

end Q472.Presentation.Modulus
