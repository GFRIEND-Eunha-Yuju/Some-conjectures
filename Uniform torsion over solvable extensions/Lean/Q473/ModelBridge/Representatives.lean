import Mathlib

/-! Integral homology representations over a finite list of orders.
The Jordan--Zassenhaus input concerns one fixed order and one fixed
underlying abelian rank. Representatives for the varying rings and their
actions are extracted from the original family. -/

namespace Q473.ModelBridge

universe u

/-- Jordan--Zassenhaus in the fixed-rank form for an order. A representation
of the order on an integral lattice specifies its left module structure. -/
def JordanZassenhaus (R : Type) [Ring R] (N : Type) [Fintype N] : Prop :=
  ∀ (I : Type u) (V : I → Type) [∀ i, AddCommGroup (V i)],
    (∀ i, Nonempty (V i ≃ₗ[ℤ] (N → ℤ))) →
    ∀ a : ∀ i, R →+* Module.End ℤ (V i),
      ∃ s : Set I, s.Finite ∧ ∀ i, ∃ j ∈ s, ∃ e : V i ≃ₗ[ℤ] V j,
        ∀ r x, e (a i r x) = a j r (e x)

variable {ι : Type u} {N : Type} [Fintype N]
  (R H : ι → Type) [∀ i, Ring (R i)] [∀ i, AddCommGroup (H i)]
  (ρ : ∀ i, R i →+* Module.End ℤ (H i))

/-- Isomorphic rings with integrally intertwined actions on homology. -/
def SameAction (i j : ι) : Prop :=
  ∃ φ : R i ≃+* R j, ∃ e : H i ≃ₗ[ℤ] H j,
    ∀ r x, e (ρ i r x) = ρ j (φ r) (e x)

/-- Pull back all actions in one isomorphism class to a fixed order.
The witnesses with a chosen ring equivalence constitute the index set. -/
theorem representatives_for_order
    (hH : ∀ i, Nonempty (H i ≃ₗ[ℤ] (N → ℤ)))
    (j : ι) (jz : JordanZassenhaus.{u} (R j) N) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, Nonempty (R i ≃+* R j) →
      ∃ k ∈ u, SameAction R H ρ i k := by
  classical
  let I := Σ i, R i ≃+* R j
  let a : ∀ p : I, R j →+* Module.End ℤ (H p.1) :=
    fun p => (ρ p.1).comp p.2.symm.toRingHom
  obtain ⟨s, hs, h⟩ := jz I (fun p => H p.1) (fun p => hH p.1) a
  refine ⟨(fun p : I => p.1) '' s, hs.image _, ?_⟩
  rintro i ⟨φ⟩
  obtain ⟨p, hp, e, he⟩ := h ⟨i, φ⟩
  refine ⟨p.1, ⟨p, hp, rfl⟩, φ.trans p.2.symm, e, ?_⟩
  intro r x
  have he' := he (φ r) x
  change e (ρ i (φ.symm (φ r)) x) = ρ p.1 (p.2.symm (φ r)) (e x) at he'
  rw [RingEquiv.symm_apply_apply] at he'
  exact he'

/-- Global finiteness uses only the fixed-order theorem on the given
finite set of ring representatives. -/
theorem finite_integral_representatives
    (hH : ∀ i, Nonempty (H i ≃ₗ[ℤ] (N → ℤ)))
    (s : Set ι) (hs : s.Finite)
    (rings : ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j))
    (jz : ∀ j ∈ s, JordanZassenhaus.{u} (R j) N) :
    ∃ u : Set ι, u.Finite ∧ ∀ i, ∃ k ∈ u, SameAction R H ρ i k := by
  classical
  have : Finite s := hs.to_subtype
  choose u hu hc using fun j : s =>
    representatives_for_order R H ρ hH j.val (jz j.val j.property)
  refine ⟨⋃ j : s, u j, Set.finite_iUnion hu, ?_⟩
  intro i
  obtain ⟨j, hj, hφ⟩ := rings i
  obtain ⟨k, hk, he⟩ := hc ⟨j, hj⟩ i hφ
  exact ⟨k, Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hk⟩, he⟩

end Q473.ModelBridge
