import Q473.PrimeBridge.Lift

/-! The integral Tate representation from compatible positive-level matrices. -/

namespace Q473.PrimeBridge

/-- Lift each coefficient to the inverse limit. Reduction at every positive
level detects equality, so the lifted matrices respect the group law. -/
theorem exists_tate_matrix {p : ℕ} [Fact p.Prime] {N Γ : Type*}
    [Fintype N] [DecidableEq N] [Group Γ]
    (M : ∀ n : ℕ, 0 < n → Γ → Matrix N N (ZMod (p ^ n)))
    (hone : ∀ n hn, M n hn 1 = 1)
    (hmul : ∀ n hn (x y : Γ), M n hn (x * y) = M n hn x * M n hn y)
    (hcompat : ∀ (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (z : Γ) (a b : N),
      ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (M n (lt_of_lt_of_le hm hmn) z a b) = M m hm z a b) :
    ∃ τ : Γ →* Matrix.GeneralLinearGroup N ℤ_[p],
      ∀ n hn (z : Γ), (τ z).val.map (PadicInt.toZModPow n) = M n hn z := by
  classical
  choose f hf using fun (z : Γ) (a b : N) =>
    (existsUnique_padic_lift (p := p) (fun n hn => M n hn z a b)
      (fun m n hm hmn => hcompat m n hm hmn z a b)).exists
  have hOne : Matrix.of (f 1) = (1 : Matrix N N ℤ_[p]) := by
    apply Matrix.ext
    intro a b
    apply padic_ext_positive
    intro n hn
    change PadicInt.toZModPow n (f 1 a b) =
      PadicInt.toZModPow n ((1 : Matrix N N ℤ_[p]) a b)
    rw [hf 1 a b n hn, hone n hn]
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hMul (x y : Γ) :
      Matrix.of (f (x * y)) = Matrix.of (f x) * Matrix.of (f y) := by
    apply Matrix.ext
    intro a b
    apply padic_ext_positive
    intro n hn
    change PadicInt.toZModPow n (f (x * y) a b) =
      PadicInt.toZModPow n (∑ c, f x a c * f y c b)
    rw [hf (x * y) a b n hn, hmul n hn x y, Matrix.mul_apply, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_mul, hf x a c n hn, hf y c b n hn]
  let ρ : Γ →* Matrix N N ℤ_[p] :=
    { toFun := fun z => Matrix.of (f z)
      map_one' := hOne
      map_mul' := hMul }
  refine ⟨ρ.toHomUnits, ?_⟩
  intro n hn z
  exact Matrix.ext fun a b => hf z a b n hn

end Q473.PrimeBridge
