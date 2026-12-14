import Q473.Main.Fixed

namespace Q473.Variety

/-- Multiplication by a positive integer on the real torus is surjective. -/
theorem torus_nsmul_surjective (d n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun z : Fin d → Additive Circle => n • z) := by
  have hpow (t : ℝ) (m : ℕ) : Circle.exp t ^ m = Circle.exp ((m : ℝ) * t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Circle.exp_add]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcancel (t : ℝ) : (n : ℝ) * (t / (n : ℝ)) = t := by
    rw [mul_comm, div_mul_cancel₀ _ hn']
  intro z
  refine ⟨fun i => Additive.ofMul
    (Circle.exp (Complex.arg ((z i).toMul : ℂ) / (n : ℝ))), ?_⟩
  funext i
  change Circle.exp (Complex.arg ((z i).toMul : ℂ) / (n : ℝ)) ^ n = (z i).toMul
  rw [hpow, hcancel, Circle.exp_arg]

end Q473.Variety
