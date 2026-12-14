import Mathlib

/-! Lifting compatible residue classes indexed by the positive powers of a prime. -/

namespace Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime]

/-- The positive levels determine a p-adic integer, since level zero is trivial. -/
theorem padic_ext_positive {x y : ℤ_[p]}
    (h : ∀ n : ℕ, 0 < n → PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    x = y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  by_cases hn : 0 < n
  · exact h n hn
  · haveI : Subsingleton (ZMod (p ^ n)) :=
      ZMod.subsingleton_iff.mpr (by rw [Nat.eq_zero_of_not_pos hn, pow_zero])
    exact Subsingleton.elim _ _

/-- Evaluating the free variable at each residue gives compatible ring maps.
Lifting these maps and evaluating at the variable recovers the desired integer. -/
theorem existsUnique_padic_lift (a : ∀ n : ℕ, 0 < n → ZMod (p ^ n))
    (ha : ∀ (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n),
      ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (a n (lt_of_lt_of_le hm hmn)) = a m hm) :
    ∃! x : ℤ_[p], ∀ (n : ℕ) (hn : 0 < n), PadicInt.toZModPow n x = a n hn := by
  let b : ∀ n : ℕ, ZMod (p ^ n) := fun n => if hn : 0 < n then a n hn else 0
  let f : ∀ n : ℕ, MvPolynomial Unit ℤ →+* ZMod (p ^ n) :=
    fun n => (MvPolynomial.aeval (R := ℤ) (fun _ : Unit => b n)).toRingHom
  have hf (n : ℕ) (u : Unit) : f n (MvPolynomial.X u) = b n :=
    MvPolynomial.aeval_X (R := ℤ) (fun _ : Unit => b n) u
  have compat : ∀ (m n : ℕ) (hmn : m ≤ n),
      (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))).comp (f n) = f m := by
    intro m n hmn
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro u
      rw [RingHom.comp_apply, hf, hf]
      by_cases hm : 0 < m
      · simpa only [b, dif_pos hm, dif_pos (lt_of_lt_of_le hm hmn)] using ha m n hm hmn
      · haveI : Subsingleton (ZMod (p ^ m)) :=
          ZMod.subsingleton_iff.mpr (by rw [Nat.eq_zero_of_not_pos hm, pow_zero])
        exact Subsingleton.elim _ _
  have hproj (n : ℕ) (hn : 0 < n) :
      PadicInt.toZModPow n (PadicInt.lift compat (MvPolynomial.X ())) = a n hn := by
    calc
      _ = f n (MvPolynomial.X ()) :=
        DFunLike.congr_fun (PadicInt.lift_spec compat n) (MvPolynomial.X ())
      _ = a n hn := by rw [hf]; exact dif_pos hn
  refine ⟨PadicInt.lift compat (MvPolynomial.X ()), hproj, ?_⟩
  intro y hy
  exact padic_ext_positive fun n hn => (hy n hn).trans (hproj n hn).symm

end Q473.PrimeBridge
