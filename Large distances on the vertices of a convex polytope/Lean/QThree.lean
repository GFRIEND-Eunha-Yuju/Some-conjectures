import QThreeCoords
import QThreeHull
import QThreeParam
import QThreeDist
import QCap
import QGraph

namespace ELV

/-- A six-clique with n pendant vertices adjacent to its apex. -/
theorem three (n : ℕ) (hn : 3 ≤ n) :
    ∃ (p : Option (Fin 5 ⊕ Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) (D : Finset ℝ),
      Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      IsTop p D 2 ∧ (largeGraph p D).chromaticNumber = ↑(6 : ℕ) ∧
      (∀ i j, i ≠ j → (largeGraph p D).Adj (some (.inl i)) (some (.inl j))) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (some (.inr i)) (some (.inr j))) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (some (.inl i)) (some (.inr j))) ∧
      (∀ i, (largeGraph p D).Adj none (some i)) := by
  obtain ⟨x,ix,hspan,hx,hd,ht⟩ := pentagon_exists
  obtain ⟨y,iy,hy,_,_⟩ := cap 2 n le_rfl hn (1/100) 1 (by norm_num) one_pos
  obtain ⟨a,b,s,t,ha,hb,hs,hst,es,et,ea,eb,ec,hs1⟩ := pyramid_params
  obtain ⟨hfull,hext⟩ := pyramid_hull x y a b ha hb hx hy hspan
  have eq : pyramidPts x y a b = pyramid x y a b := by
    funext i
    rcases i with _ | (i|i) <;> rfl
  rw [← eq] at hfull hext
  obtain ⟨htop,hl,hr,hc,hap⟩ :=
    pyramid_distances x y a b s t hs hst es et ea eb ec hs1 hx hy hd ht
  exact ⟨pyramidPts x y a b, {s,t}, pyramid_injective x y a b ha hb ix iy,
    hfull, hext, htop, leaf_chromatic _ hl hr hc hap, hl, hr, hc, hap⟩

#print axioms ELV.three
end ELV
