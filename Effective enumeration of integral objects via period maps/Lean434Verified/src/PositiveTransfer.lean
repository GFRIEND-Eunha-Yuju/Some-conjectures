import JacTransfer

namespace PositiveTransfer
open MvPolynomial

variable {K F σ ι τ : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [Finite σ] [Finite τ]

theorem transfer_system (p : ι → MvPolynomial σ K) (q : τ → MvPolynomial σ K)
    (h : ∃ x : σ → F, (∀ i, aeval x (p i) = 0) ∧ ∀ j, aeval x (q j) ≠ 0) :
    ∃ y : σ → K, (∀ i, aeval y (p i) = 0) ∧ ∀ j, aeval y (q j) ≠ 0 := by
  obtain ⟨x, hx, hq⟩ := h
  let r : ι ⊕ τ → MvPolynomial (σ ⊕ τ) K :=
    Sum.elim (fun i => rename Sum.inl (p i))
      (fun j => rename Sum.inl (q j) * X (Sum.inr j) - 1)
  have hr : ∃ z : σ ⊕ τ → F, ∀ i, aeval z (r i) = 0 := by
    refine ⟨Sum.elim x (fun j => (aeval x (q j))⁻¹), ?_⟩
    rintro (i | j)
    · simpa [r, aeval_rename, Function.comp_def] using hx i
    · simp [r, aeval_rename, Function.comp_def, hq]
  obtain ⟨y, hy⟩ := Bridge434.Jac.transfer_common_zero K r hr
  refine ⟨y ∘ Sum.inl, fun i => ?_, fun j hj => ?_⟩
  · simpa [r, aeval_rename] using hy (Sum.inl i)
  · have he := hy (Sum.inr j)
    change aeval y (rename Sum.inl (q j) * X (Sum.inr j) - 1) = 0 at he
    rw [map_sub, map_mul, aeval_rename, hj, zero_mul, map_one] at he
    exact zero_ne_one (sub_eq_zero.mp he)

theorem transfer_pattern [Finite ι] (p : ι → MvPolynomial σ K) (x : σ → F) :
    ∃ y : σ → K, ∀ i, aeval y (p i) = 0 ↔ aeval x (p i) = 0 := by
  classical
  obtain ⟨y, hy, hn⟩ := transfer_system
    (fun i : {i // aeval x (p i) = 0} => p i.val)
    (fun i : {i // aeval x (p i) ≠ 0} => p i.val)
    (F := F) ⟨x, fun i => i.property, fun i => i.property⟩
  refine ⟨y, fun i => ⟨fun hi => ?_, fun hi => hy ⟨i, hi⟩⟩⟩
  by_contra h
  exact hn ⟨i, h⟩ hi

#print axioms transfer_system
#print axioms transfer_pattern
end PositiveTransfer

