import QFour
import QThree

noncomputable section
namespace ELV

/-- The dimensions and numbers of points in the polygon–cap construction,
in terms of the parameters of the paper. -/
theorem large_distances (d k n : ℕ) (hd : 4 ≤ d) (hk : 1 ≤ k) (hn : 2*k+d ≤ n) :
    Module.finrank ℝ (Ambient (d-2)) = d ∧
    Fintype.card (Fin (2*k+1) ⊕ Fin (n-(2*k+1))) = n ∧
    ∃ (p : Fin (2*k+1) ⊕ Fin (n-(2*k+1)) → Ambient (d-2)) (D : Finset ℝ),
      Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      IsTop p D k ∧
      (∀ i j, i ≠ j → (largeGraph p D).Adj (.inl i) (.inl j)) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (.inr i) (.inr j)) ∧
      (∀ i j, (largeGraph p D).Adj (.inl i) (.inr j)) ∧
      (largeGraph p D).chromaticNumber = ↑(2*k+2 : ℕ) := by
  refine ⟨?_, ?_, orthogonal_join (d-2) k (n-(2*k+1)) (by omega) hk (by omega)⟩
  · rw [ambient_dim]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- The three-dimensional counterexample with exactly n vertices. -/
theorem two_distances (n : ℕ) (hn : 9 ≤ n) :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 3 ∧
    Fintype.card (Option (Fin 5 ⊕ Fin (n-6))) = n ∧
    ∃ (p : Option (Fin 5 ⊕ Fin (n-6)) → WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (D : Finset ℝ),
      Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      IsTop p D 2 ∧ (largeGraph p D).chromaticNumber = ↑(6 : ℕ) ∧
      (∀ i j, i ≠ j → (largeGraph p D).Adj (some (.inl i)) (some (.inl j))) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (some (.inr i)) (some (.inr j))) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (some (.inl i)) (some (.inr j))) ∧
      (∀ i, (largeGraph p D).Adj none (some i)) := by
  refine ⟨?_, ?_, three (n-6) (by omega)⟩
  · rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
    simp
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega

end ELV

#print axioms ELV.large_distances
#print axioms ELV.two_distances
#print axioms ELV.no_uniform_bound
#print axioms ELV.counterexample
#print axioms Q410.borsuk_le
