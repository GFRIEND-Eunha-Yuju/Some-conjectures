import Mathlib
import Q476.GeomPivotBasis
import Q476.GeomPivot
import Q476.GeomCells
import Q476.GeomBlocks

/-!
# Q476. From homogeneous pivots to cells in exponent space

One finite forbidden set works in every degree. We transport the actual
standard-index predicate along the equivalence between finitely supported
exponents and ordinary functions on the finite set of variables.
-/

namespace Q476.GeomCellPivot

open GeomCells

variable {σ R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra K R]
    (m : MonomialOrder σ) (deg : (σ →₀ ℕ) →+ (Fin 3 → ℕ)) (v : (σ →₀ ℕ) → R)

/-- The divisibility order is unchanged by forgetting finite support. -/
theorem finite_forbidden [Finite σ] (hv : ∀ a b, v (a + b) = v a * v b) :
    ∃ A : Finset (σ → ℕ), ∀ e, GeomPivotBasis.standard K m.toSyn deg v e ↔
      Standard A e := by
  obtain ⟨s, hs⟩ := GeomPivot.finite_forbidden K m deg v hv
  let emb := (Finsupp.equivFunOnFinite : (σ →₀ ℕ) ≃ (σ → ℕ)).toEmbedding
  refine ⟨s.map emb, fun e => ?_⟩
  rw [hs e]
  constructor
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact h b hb
  · intro h b hb
    exact h (emb b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)

/-- This is the same forbidden set used to count the degree fibers. -/
theorem standard_of_cell (A : Finset (σ → ℕ))
    (hA : ∀ e, GeomPivotBasis.standard K m.toSyn deg v e ↔ Standard A e)
    (M : ℕ) (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) (x : Free c.val →₀ ℕ) :
    GeomPivotBasis.standard K m.toSyn deg v (Finsupp.embDomain
      (Function.Embedding.subtype (fun i => (c.val i).val = M)) x) :=
  (hA _).mpr (standard_embDomain A M hM c x)

variable [Fintype σ]

/-- Restrict the change of exponent representation to one graded piece. -/
noncomputable def fiberEquiv (block : σ → Fin 3)
    (hdeg : ∀ e, deg e = GeomBlocks.degree block e)
    (A : Finset (σ → ℕ))
    (hA : ∀ e, GeomPivotBasis.standard K m.toSyn deg v e ↔ Standard A e)
    (n : Fin 3 → ℕ) :
    {e // deg e = n ∧ GeomPivotBasis.standard K m.toSyn deg v e} ≃
      {x : σ → ℕ // Standard A x ∧ ∀ j, GeomBlocks.degree block x j = n j} := by
  refine Equiv.subtypeEquiv Finsupp.equivFunOnFinite ?_
  intro e
  constructor
  · rintro ⟨hd, hs⟩
    exact ⟨(hA e).mp hs, congrFun ((hdeg e).symm.trans hd)⟩
  · rintro ⟨hs, hd⟩
    exact ⟨(hdeg e).trans (funext hd), (hA e).mpr hs⟩

theorem finite_forbidden_card (hv : ∀ a b, v (a + b) = v a * v b)
    (block : σ → Fin 3) (hdeg : ∀ e, deg e = GeomBlocks.degree block e) :
    ∃ A : Finset (σ → ℕ),
      (∀ e, GeomPivotBasis.standard K m.toSyn deg v e ↔ Standard A e) ∧
      ∀ n : Fin 3 → ℕ, Nat.card {e // deg e = n ∧ GeomPivotBasis.standard K m.toSyn deg v e} =
        Nat.card {x : σ → ℕ // Standard A x ∧ ∀ j, GeomBlocks.degree block x j = n j} := by
  obtain ⟨A, hA⟩ := finite_forbidden K m deg v hv
  exact ⟨A, hA, fun n => Nat.card_congr (fiberEquiv K m deg v block hdeg A hA n)⟩

end Q476.GeomCellPivot
