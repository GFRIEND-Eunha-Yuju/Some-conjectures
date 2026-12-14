import Q472.Arithmetic.Places

/-!
# Bounding the fixed exceptional places by the root heights

Each root contributes at most twice its normalized height. Summing over
the roots gives an integer bound even if the supports overlap. This avoids
computing the union of prime supports when choosing a cutoff.
-/

namespace Q472.Arithmetic.BadBound

variable {K P I : Type*} [Field K] [NumberField K] [Fintype I]

theorem bad_le (S : Places K P) (x : I → Kˣ) {B : ℕ}
    (hx : ∀ i, _root_.Height.logHeight₁ (x i : K) ≤ (B : ℝ)) :
    (∑ v ∈ S.bad x, S.weight v) ≤ 2 * (Fintype.card I : ℝ) * (B : ℝ) := by
  classical
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hd' : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ i : I, ∑ v ∈ S.support (x i), S.weight v := by
      have cover : ∀ v ∈ S.bad x, v ∈ (∅ : Finset P) ∨
          ∃ i ∈ (Finset.univ : Finset I), v ∈ S.support (x i) := by
        intro v hv
        unfold Places.bad at hv
        exact Or.inr (Finset.mem_biUnion.mp hv)
      simpa only [Finset.sum_empty, zero_add] using
        Height.Weights.radical_le Finset.univ ∅ (S.bad x) (fun i => S.support (x i))
          S.weight S.nonneg cover
    _ ≤ ∑ _i : I, 2 * (B : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine (Local.support_le (x i) (S.support (x i)) S.place S.inj S.weight
        (S.local_bound (x i))).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      unfold Height.NumberField.height
      exact (div_le_self (_root_.Height.zero_le_logHeight₁ _) hd').trans (hx i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem cost_le (S : Places K P) (x : I → Kˣ) (p : I → Polynomial K) {B E : ℕ}
    (hx : ∀ i, _root_.Height.logHeight₁ (x i : K) ≤ (B : ℝ))
    (hp : Coefficients.cost p ≤ (E : ℝ)) :
    S.cost x p ≤ ((2 * Fintype.card I * B + 2 * E : ℕ) : ℝ) := by
  unfold Places.cost
  push_cast
  exact add_le_add (bad_le S x hx) (mul_le_mul_of_nonneg_left hp (by norm_num))

theorem cost_nonneg (S : Places K P) (x : I → Kˣ) (p : I → Polynomial K) :
    0 ≤ S.cost x p := by
  unfold Places.cost
  exact add_nonneg (Finset.sum_nonneg fun v _ => S.nonneg v)
    (mul_nonneg (by norm_num) (Coefficients.cost_nonneg p))

end Q472.Arithmetic.BadBound
