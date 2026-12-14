import Mathlib

/-! Detection of integral endomorphisms by their actions modulo every positive integer. -/

namespace Q473.Variety

theorem integral_matrix_ext {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ}
    (h : ∀ n : ℕ, 0 < n → ∀ x : Fin d → ZMod n,
      (M.map (Int.castRingHom (ZMod n))).mulVec x =
      (N.map (Int.castRingHom (ZMod n))).mulVec x) :
    M = N := by
  apply Matrix.ext
  intro i j
  by_contra hne
  let n := (M i j - N i j).natAbs + 1
  have he : M.map (Int.castRingHom (ZMod n)) = N.map (Int.castRingHom (ZMod n)) :=
    Matrix.ext_of_mulVec_single (fun k => h n (Nat.succ_pos _) (Pi.single k 1))
  have hij : (M i j : ZMod n) = (N i j : ZMod n) :=
    congrArg (fun P : Matrix (Fin d) (Fin d) (ZMod n) => P i j) he
  have hz : ((M i j - N i j : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, hij, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz
  have hd : n ∣ (M i j - N i j).natAbs := by
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hd)

end Q473.Variety
