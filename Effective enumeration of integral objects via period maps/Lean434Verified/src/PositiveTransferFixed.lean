import PositiveTransferDNF
import PositiveTransferParam
import IntRep

open OAI.NumberTheory.Transcendence MvPolynomial
namespace PositiveTransfer

variable {K F σ τ ι : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Finite σ]

theorem transfer_dnf_fixed (a : τ → K)
    (L : List (List (MvPolynomial (σ ⊕ τ) K) × List (MvPolynomial (σ ⊕ τ) K)))
    (h : ∃ x : σ → F, DNF L (Sum.elim x (algebraMap K F ∘ a))) :
    ∃ y : σ → K, DNF L (Sum.elim y a) := by
  obtain ⟨x, c, hc, hp, hq⟩ := h
  obtain ⟨y, hy, hz⟩ := transfer_system (F := F)
    (fun i => «specialize» a (c.1.get i)) (fun j => «specialize» a (c.2.get j))
    ⟨x, fun i => by rw [specialize_eval]; exact hp _ (c.1.get_mem i),
      fun j => by rw [specialize_eval]; exact hq _ (c.2.get_mem j)⟩
  refine ⟨y, c, hc, ?_, ?_⟩
  · intro p hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    rw [← specialize_self]
    exact hy i
  · intro q hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    rw [← specialize_self]
    exact hz j

theorem transfer_predicate_fixed [Finite ι] (a : τ → K)
    (p : ι → MvPolynomial (σ ⊕ τ) K) (P : (ι → Prop) → Prop)
    (h : ∃ x : σ → F, P (fun i => aeval (Sum.elim x (algebraMap K F ∘ a)) (p i) = 0)) :
    ∃ y : σ → K, P (fun i => aeval (Sum.elim y a) (p i) = 0) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := transfer_pattern (fun i => «specialize» a (p i)) x
  refine ⟨y, ?_⟩
  have he : (fun i => aeval (Sum.elim y a) (p i) = 0) =
      (fun i => aeval (Sum.elim x (algebraMap K F ∘ a)) (p i) = 0) := by
    funext i
    apply propext
    rw [← specialize_self, ← specialize_eval]
    exact hy i
  rw [he]
  exact hx

theorem qbar_dnf_fixed (a : τ → qbar)
    (L : List (List (MvPolynomial (σ ⊕ τ) qbar) × List (MvPolynomial (σ ⊕ τ) qbar)))
    (h : ∃ x : σ → ℂ, DNF L (Sum.elim x (fun i => (a i : ℂ)))) :
    ∃ y : σ → qbar, DNF L (Sum.elim y a) :=
  transfer_dnf_fixed (F := ℂ) a L h

theorem qbar_dnf (L : List (List (MvPolynomial σ qbar) × List (MvPolynomial σ qbar)))
    (h : ∃ x : σ → ℂ, DNF L x) : ∃ y : σ → qbar, DNF L y :=
  transfer_dnf L h

#print axioms qbar_dnf
#print axioms qbar_dnf_fixed
#print axioms transfer_predicate_fixed
end PositiveTransfer
