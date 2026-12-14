import Q474.EffectiveGap
import Q474.Counter.RootOrbit

/-! A genuinely varying coordinate ratio and its effective positive slope. -/

namespace Q474.Counter
open OAI.NumberTheory.Transcendence.Arith

private theorem powers_injective_of_nontorsion {G : Type*} [Group G] {x : G}
    (hx : ¬ IsOfFinOrder x) : Function.Injective (fun n : ℕ => x ^ n) := by
  have aux (m n : ℕ) (hlt : m < n) (he : x ^ m = x ^ n) : False := by
    apply hx
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    apply mul_left_cancel (a := x ^ m)
    rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he]
  intro m n h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact (aux m n hmn h).elim
  · exact hmn
  · exact (aux n m hmn h.symm).elim

variable {K ι : Type*} [Field K] [NumberField K]

theorem root_ratio_injective (b : ι → Kˣ)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j))
    {i j : ι} (hij : i ≠ j) {w : ℕ} (hw : 0 < w) :
    Function.Injective (fun m : ℕ => (((b i : K) / (b j : K)) ^ w) ^ m) := by
  intro m n he
  apply Nat.eq_of_mul_eq_mul_left hw
  apply powers_injective_of_nontorsion (hnt i j hij)
  apply Units.ext
  change (((b i / b j) ^ (w * m) : Kˣ) : K) = (((b i / b j) ^ (w * n) : Kˣ) : K)
  simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, pow_mul] using he

theorem root_ratio_scale (b : ι → Kˣ)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j))
    {i j : ι} (hij : i ≠ j) {w : ℕ} (hw : 0 < w) :
    ∃ N : ℕ, 0 < N ∧ 4 ≤ (N : ℝ) * height (((b i : K) / (b j : K)) ^ w) :=
  Q474.slope_scale_exists _ (root_ratio_injective b hnt hij hw)

theorem root_ratio_eval (b : ι → Kˣ) (i j : ι) (w m : ℕ) :
    ((b i : K) ^ w) ^ m / ((b j : K) ^ w) ^ m =
      (((b i : K) / (b j : K)) ^ w) ^ m := by rw [div_pow, div_pow]

end Q474.Counter
