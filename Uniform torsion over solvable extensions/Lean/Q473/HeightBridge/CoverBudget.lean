import Q473.HeightBridge.PolyBounds

/-!
# Local lower bounds from a homogeneous covering identity

At a normalized point the certificate represents one as a sum of products.
Choose a denominator of maximal absolute value. The ultrametric inequality
saves the factor equal to the number of charts at every finite place.
-/

open Filter

namespace Q473.Height

private theorem cover_sum_le {k A : Type*} [Field k] (v : AbsoluteValue k ℝ)
    (hv : ∀ y z : k, v (y + z) ≤ max (v y) (v z))
    (f : A → k) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, v (f a) ≤ B)
    (s : Finset A) : v (∑ a ∈ s, f a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, v.map_zero]; exact hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (hf a) ih)

/-- A single system of constants suffices for all normalized points,
all scalar representatives and all possible normalizing coordinates. -/
theorem cover_budget {k D A P V : Type*} [Field k] [Fintype D] [Fintype A] [Nonempty A]
    (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (x : P → D → k) (Q : A → MvPolynomial D k) (N : D → ℕ)
    (G : D → A → MvPolynomial D k)
    (cert : ∀ p (c : k) i, ((c • x p) i) ^ N i =
      ∑ a, MvPolynomial.eval (c • x p) (Q a) * MvPolynomial.eval (c • x p) (G i a)) :
    ∃ C : V → ℝ, (∀ u, 1 ≤ C u) ∧ (∀ᶠ u in cofinite, C u = 1) ∧
      ∀ u p (c : k), (∀ j, v u ((c • x p) j) ≤ 1) → (∃ i, (c • x p) i = 1) →
        ∃ a, 1 ≤ C u * v u (MvPolynomial.eval (c • x p) (Q a)) := by
  classical
  obtain ⟨B, hB, hgood, hpoly⟩ :=
    poly_family_budget v hv hu (fun ia : D × A => G ia.1 ia.2)
  let ultra (u : V) : Prop := ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z)
  let C (u : V) := if ultra u then B u else (Fintype.card A : ℝ) * B u
  refine ⟨C, ?_, ?_, ?_⟩
  · intro u
    by_cases h : ultra u
    · simpa only [C, if_pos h] using hB u
    · have hcard : (1 : ℝ) ≤ Fintype.card A := by
        exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
      simp only [C, if_neg h]
      exact one_le_mul_of_one_le_of_one_le hcard (hB u)
  · filter_upwards [hv, hgood] with u hu' hgood'
    have h : ultra u := hu'
    simp only [C, if_pos h, hgood']
  · intro u p c hx hi
    obtain ⟨i, hi⟩ := hi
    let value (a : A) := v u (MvPolynomial.eval (c • x p) (Q a))
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ value Finset.univ_nonempty
    let term (b : A) := MvPolynomial.eval (c • x p) (Q b) *
      MvPolynomial.eval (c • x p) (G i b)
    have hsum : (∑ b, term b) = 1 := by
      exact (cert p c i).symm.trans (by rw [hi, one_pow])
    have hterm (b : A) : v u (term b) ≤ B u * value a := by
      unfold term
      rw [(v u).map_mul, mul_comm (B u)]
      exact mul_le_mul (ha b (Finset.mem_univ b)) (hpoly u (i, b) (c • x p) hx)
        ((v u).nonneg _) ((v u).nonneg _)
    have hsumv : 1 = v u (∑ b, term b) := by rw [hsum, (v u).map_one]
    refine ⟨a, ?_⟩
    change 1 ≤ C u * value a
    by_cases h : ultra u
    · simp only [C, if_pos h]
      exact hsumv.le.trans (cover_sum_le (v u) h term
        (mul_nonneg (zero_le_one.trans (hB u)) ((v u).nonneg _)) hterm Finset.univ)
    · simp only [C, if_neg h, mul_assoc]
      calc
        1 = v u (∑ b, term b) := hsumv
        _ ≤ ∑ b, v u (term b) := (v u).sum_le Finset.univ term
        _ ≤ ∑ _b : A, B u * value a := Finset.sum_le_sum fun b _ => hterm b
        _ = (Fintype.card A : ℝ) * (B u * value a) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Q473.Height
