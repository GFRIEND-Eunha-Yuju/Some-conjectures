import Mathlib

/-!
# Local estimates for a homogeneous expression

A degree `d` monomial is given by a list of `d` coordinate indices.
Repetitions are allowed. At degree zero the product is empty.
-/

open Filter

namespace Q473.Height

variable {k D T : Type*} [Field k] {d : ℕ} {X : ℝ}

/-- Bound each factor separately, including a coefficient outside the product. -/
theorem monomial_le (v : AbsoluteValue k ℝ) (c : k) (a : Fin d → D)
    (x : D → k) (hx : ∀ j, v (x j) ≤ X) :
    v (c * ∏ j : Fin d, x (a j)) ≤ v c * X ^ d := by
  rw [v.map_mul, v.map_prod]
  refine mul_le_mul_of_nonneg_left ?_ (v.nonneg c)
  calc
    (∏ j : Fin d, v (x (a j))) ≤ ∏ _j : Fin d, X :=
      Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun j _ => hx (a j))
    _ = X ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum of the absolute values of the coefficients works at every place. -/
theorem homogeneous_le (v : AbsoluteValue k ℝ)
    (s : Finset T) (c : T → k) (a : T → Fin d → D)
    (x : D → k) (hx : ∀ j, v (x j) ≤ X) :
    v (∑ t ∈ s, c t * ∏ j : Fin d, x (a t j)) ≤
      (∑ t ∈ s, v (c t)) * X ^ d := by
  refine (v.sum_le s (fun t => c t * ∏ j : Fin d, x (a t j))).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => monomial_le v (c t) (a t) x hx

/-- At a nonarchimedean place with integral coefficients, the constant is one.
The explicit lower bound on `X` also handles the empty sum with no coordinates. -/
theorem homogeneous_le_nonarchimedean (v : AbsoluteValue k ℝ)
    (hv : ∀ y z : k, v (y + z) ≤ max (v y) (v z))
    (s : Finset T) (c : T → k) (a : T → Fin d → D)
    (hc : ∀ t ∈ s, v (c t) ≤ 1)
    (x : D → k) (hX : 0 ≤ X) (hx : ∀ j, v (x j) ≤ X) :
    v (∑ t ∈ s, c t * ∏ j : Fin d, x (a t j)) ≤ X ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, v.map_zero]
    exact pow_nonneg hX d
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    refine (hv _ _).trans (max_le ?_ ?_)
    · refine (monomial_le v (c t) (a t) x hx).trans ?_
      exact mul_le_of_le_one_left (pow_nonneg hX d) (hc t (Finset.mem_insert_self t s))
    · exact ih fun r hr => hc r (Finset.mem_insert_of_mem hr)

/-- A numerator and denominator of the same degree have a common system of
local bounds. Both the exceptional set and the bounds are independent of the
point. The last inequality has the form used in `rational_height_le`. -/
theorem homogeneous_pair_bounds {V U : Type*} (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ w in cofinite, ∀ y z : k, v w (y + z) ≤ max (v w y) (v w z))
    (s : Finset T) (c : T → k) (a : T → Fin d → D)
    (t : Finset U) (b : U → k) (e : U → Fin d → D)
    (hc : ∀ i ∈ s, ∀ᶠ w in cofinite, v w (c i) ≤ 1)
    (hb : ∀ i ∈ t, ∀ᶠ w in cofinite, v w (b i) ≤ 1) :
    ∃ (B : Finset V) (C : V → ℝ), (∀ w, 1 ≤ C w) ∧
      (∀ w, w ∉ B → C w = 1) ∧
      ∀ (x : D → k) (X : V → ℝ), (∀ w, 0 < X w) →
        (∀ w j, v w (x j) ≤ X w) → ∀ w,
        max (v w (∑ i ∈ s, c i * ∏ j : Fin d, x (a i j)))
            (v w (∑ i ∈ t, b i * ∏ j : Fin d, x (e i j))) ≤ C w * X w ^ d := by
  classical
  let good (w : V) : Prop :=
    (∀ y z : k, v w (y + z) ≤ max (v w y) (v w z)) ∧
    (∀ i ∈ s, v w (c i) ≤ 1) ∧ (∀ i ∈ t, v w (b i) ≤ 1)
  have hc' : ∀ᶠ w in cofinite, ∀ i ∈ s, v w (c i) ≤ 1 :=
    (eventually_all_finset s).mpr hc
  have hb' : ∀ᶠ w in cofinite, ∀ i ∈ t, v w (b i) ≤ 1 :=
    (eventually_all_finset t).mpr hb
  have hg : ∀ᶠ w in cofinite, good w := hv.and (hc'.and hb')
  have hfinite := eventually_cofinite.mp hg
  let C (w : V) : ℝ := if good w then 1 else
    max 1 (max (∑ i ∈ s, v w (c i)) (∑ i ∈ t, v w (b i)))
  refine ⟨hfinite.toFinset, C, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : good w
    · simp only [C, if_pos hw, le_refl]
    · simp only [C, if_neg hw]
      exact le_max_left _ _
  · intro w hw
    have hgood : good w := by
      by_contra h
      exact hw (hfinite.mem_toFinset.mpr h)
    simp only [C, if_pos hgood]
  · intro x X hX hx w
    by_cases hw : good w
    · simp only [C, if_pos hw, one_mul]
      exact max_le
        (homogeneous_le_nonarchimedean (v w) hw.1 s c a hw.2.1 x (hX w).le (hx w))
        (homogeneous_le_nonarchimedean (v w) hw.1 t b e hw.2.2 x (hX w).le (hx w))
    · simp only [C, if_neg hw]
      refine max_le ((homogeneous_le (v w) s c a x (hx w)).trans ?_)
        ((homogeneous_le (v w) t b e x (hx w)).trans ?_)
      · exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg (hX w).le d)
      · exact mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg (hX w).le d)

end Q473.Height
