import PositiveTransferDNF
open MvPolynomial
namespace PositiveTransfer
variable {K F σ : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Finite σ]

/-- A complex solution outside any prescribed finite table can be
specialized while avoiding all the same rows. -/
theorem transfer_avoiding
    (L : List (List (MvPolynomial σ K) × List (MvPolynomial σ K)))
    (s : Set (σ → K)) (hs : s.Finite)
    (h : ∃ x : σ → F, DNF L x ∧ ∀ u ∈ s, x ≠ algebraMap K F ∘ u) :
    ∃ y : σ → K, DNF L y ∧ y ∉ s := by
  classical
  obtain ⟨x, ⟨c, hc, hp, hq⟩, hx⟩ := h
  letI := hs.fintype
  have sep (u : s) : ∃ i, x i ≠ algebraMap K F (u.val i) := by
    by_contra! he
    exact hx _ u.property (funext he)
  choose i hi using sep
  let q : Fin c.2.length ⊕ s → MvPolynomial σ K :=
    Sum.elim c.2.get (fun u => X (i u) - C (u.val (i u)))
  have hn : ∀ j, aeval x (q j) ≠ 0 := by
    rintro (j | u)
    · exact hq _ (c.2.get_mem j)
    · change aeval x (X (i u) - C (u.val (i u)) : MvPolynomial σ K) ≠ 0
      rw [map_sub, aeval_X, aeval_C]
      exact sub_ne_zero.mpr (hi u)
  obtain ⟨y, hy, hz⟩ := transfer_system (F := F) c.1.get q
    ⟨x, fun j => hp _ (c.1.get_mem j), hn⟩
  refine ⟨y, ⟨c, hc, ?_, ?_⟩, ?_⟩
  · intro p hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
    exact hy j
  · intro p hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
    exact hz (Sum.inl j)
  · intro hm
    apply hz (Sum.inr ⟨y, hm⟩)
    simp [q]

#print axioms transfer_avoiding
end PositiveTransfer
