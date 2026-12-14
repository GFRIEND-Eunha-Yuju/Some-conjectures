import Mathlib

namespace Q473.Height

variable {P A D k : Type*} [Field k] [Fintype A]

/-- Extract identities over the coefficient field before evaluating
or choosing any projective representatives. -/
theorem coordinate_ideal_identities (I : Ideal (MvPolynomial D k))
    (Q : A → MvPolynomial D k)
    (hcover : ∀ i, MvPolynomial.X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical) :
    ∃ (N : D → ℕ) (G : D → A → MvPolynomial D k) (H : D → MvPolynomial D k),
      ∀ i, H i ∈ I ∧ MvPolynomial.X i ^ N i = H i + ∑ a, Q a * G i a := by
  classical
  have h (i : D) : ∃ (n : ℕ) (g : A → MvPolynomial D k) (f : MvPolynomial D k),
      f ∈ I ∧ MvPolynomial.X i ^ n = f + ∑ a, Q a * g a := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, MvPolynomial.X i ^ n ∈ I ⊔ Ideal.span (Set.range Q) :=
      hcover i
    obtain ⟨f, hf, z, hz, he⟩ := Submodule.mem_sup.mp hn
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    refine ⟨n, g, f, hf, ?_⟩
    rw [← he, ← hg]
    exact congrArg (f + ·) (Finset.sum_congr rfl fun a _ => mul_comm (g a) (Q a))
  choose N G H hmem heq using h
  exact ⟨N, G, H, fun i => ⟨hmem i, heq i⟩⟩

/-- One polynomial certificate works for every point and every scalar,
including the zero scalar when the prescribed vanishing holds there. -/
theorem coordinate_powers_of_radical (x : P → D → k) (I : Ideal (MvPolynomial D k))
    (Q : A → MvPolynomial D k)
    (hvanish : ∀ p (c : k) f, f ∈ I → MvPolynomial.eval (c • x p) f = 0)
    (hcover : ∀ i, MvPolynomial.X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical) :
    ∃ (N : D → ℕ) (G : D → A → MvPolynomial D k), ∀ p (c : k) i,
      ((c • x p) i) ^ N i =
        ∑ a, MvPolynomial.eval (c • x p) (Q a) * MvPolynomial.eval (c • x p) (G i a) := by
  obtain ⟨N, G, H, h⟩ := coordinate_ideal_identities I Q hcover
  refine ⟨N, G, ?_⟩
  intro p c i
  have he := congrArg (MvPolynomial.eval (c • x p)) (h i).2
  rw [map_pow, MvPolynomial.eval_X, map_add, hvanish p c _ (h i).1, zero_add, map_sum] at he
  simpa only [map_mul] using he

end Q473.Height
