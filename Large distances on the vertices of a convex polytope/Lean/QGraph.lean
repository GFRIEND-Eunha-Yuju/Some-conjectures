import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/- Both chromatic numbers follow from an explicit colouring and an Option-indexed
clique. This avoids enumerating colourings, even for arbitrarily many leaves. -/
namespace ELV
open SimpleGraph

theorem join_chromatic {m n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin m ⊕ Fin n))
    (hl : ∀ i j, i ≠ j → G.Adj (.inl i) (.inl j))
    (hr : ∀ i j, ¬ G.Adj (.inr i) (.inr j))
    (hc : ∀ i j, G.Adj (.inl i) (.inr j)) :
    G.chromaticNumber = ↑(m + 1 : ℕ) := by
  apply le_antisymm
  · apply Colorable.chromaticNumber_le
    refine ⟨Coloring.mk (Sum.elim Fin.succ (fun _ => 0)) ?_⟩
    rintro (i|i) (j|j) h
    · exact fun e => h.ne (congrArg Sum.inl (Fin.succ_injective _ e))
    · exact Fin.succ_ne_zero i
    · exact (Fin.succ_ne_zero j).symm
    · exact (hr i j h).elim
  · let f : Option (Fin m) → Fin m ⊕ Fin n
      | none => .inr ⟨0, hn⟩
      | some i => .inl i
    refine le_chromaticNumber_of_pairwise_adj (by simp [Nat.card_eq_fintype_card]) f ?_
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact (hc j _).symm
    · exact hc i _
    · exact hl i j (fun e => h (congrArg some e))

theorem leaf_chromatic {n : ℕ} (G : SimpleGraph (Option (Fin 5 ⊕ Fin n)))
    (hl : ∀ i j, i ≠ j → G.Adj (some (.inl i)) (some (.inl j)))
    (hr : ∀ i j, ¬ G.Adj (some (.inr i)) (some (.inr j)))
    (hc : ∀ i j, ¬ G.Adj (some (.inl i)) (some (.inr j)))
    (ha : ∀ i, G.Adj none (some i)) : G.chromaticNumber = ↑(6 : ℕ) := by
  apply le_antisymm
  · apply Colorable.chromaticNumber_le
    let c : Option (Fin 5 ⊕ Fin n) → Fin 6
      | none => 0
      | some (.inl i) => i.succ
      | some (.inr _) => (0 : Fin 5).succ
    refine ⟨Coloring.mk c ?_⟩
    rintro (_|(i|i)) (_|(j|j)) h
    all_goals first
      | exact (h.ne rfl).elim
      | exact (Fin.succ_ne_zero _).symm
      | exact Fin.succ_ne_zero _
      | exact (hr _ _ h).elim
      | exact (hc _ _ h).elim
      | exact (hc _ _ h.symm).elim
      | exact fun e => h.ne (congrArg some (congrArg Sum.inl (Fin.succ_injective _ e)))
  · let f : Option (Fin 5) → Option (Fin 5 ⊕ Fin n) := Option.map Sum.inl
    refine le_chromaticNumber_of_pairwise_adj (by simp [Nat.card_eq_fintype_card]) f ?_
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact ha _
    · exact (ha _).symm
    · exact hl i j (fun e => h (congrArg some e))

end ELV
