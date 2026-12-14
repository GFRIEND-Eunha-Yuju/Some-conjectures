import Mathlib
import Q476.GeomCellPivot
import Q476.GeomEvalTransfer
import Q476.GeomFreeCells
import Q476.GeomHilbertCells
import Q476.GeomMonomials

/-!
# Hilbert polynomial of an actual three-block evaluation ring

On an affine chart each projective coordinate has a chosen representative
in the coordinate algebra B. Its inclusion in a field E of transcendence
degree two is used to bound the free coordinates in the standard cells.
-/

namespace Q476.GeomGraphHilbert

open GeomMonomials GeomHilbertCells GeomCells

variable {K E X J : Type*} [Field K] [Field E] [Algebra K E]
    {D : Fin 2 → Type*} [∀ i, Fintype (D i)] [Fintype J]

/-- The dimension is taken after evaluating on the given chart. -/
noncomputable def hilbert (x : X → ∀ i, D i → K) (y : X → J → K)
    (n : Fin 3 → ℕ) : ℕ :=
  Module.finrank K (GeomGraded.values x y ![n 0, n 2] (n 1))

theorem hilbert_eq_card (x : X → ∀ i, D i → K) (y : X → J → K)
    (m : MonomialOrder (Sigma D ⊕ J)) (n : Fin 3 → ℕ) :
    hilbert x y n =
      Nat.card {a // degree D J a = n ∧
        GeomPivotBasis.standard K m.toSyn (degree D J) (vector x y) a} := by
  unfold hilbert
  rw [finrank_values x y _ _ m.toSyn m.toSyn.injective]
  have hn : (![n 0, n 1, n 2] : Fin 3 → ℕ) = n := by
    funext i
    fin_cases i <;> rfl
  change Nat.card {a // degree D J a = ![n 0, n 1, n 2] ∧
    GeomPivotBasis.standard K m.toSyn (degree D J) (vector x y) a} = _
  rw [hn]

/-- No statement about the Hilbert polynomial is required of the input. -/
theorem eventually_quadratic (x : X → ∀ i, D i → K) (y : X → J → K)
    (m : MonomialOrder (Sigma D ⊕ J)) (B : Subalgebra K (X → K))
    (a : Sigma D ⊕ J → B)
    (ha : ∀ i, (a i : X → K) = fun z => GeomLocal.coordinates (x z) (y z) i)
    (η : B →ₐ[K] E) (hη : Function.Injective η)
    (hE : Algebra.trdeg K E = 2) :
    EventuallyQuadratic (hilbert x y) := by
  classical
  obtain ⟨A, hA, card⟩ := GeomCellPivot.finite_forbidden_card K m
    (degree D J) (vector x y) (vector_add x y) (block D J) (fun _ => rfl)
  have hv : ∀ d : (Sigma D ⊕ J) →₀ ℕ, vector x y d =
      d.prod fun i n => (a i : X → K) ^ n := by
    intro d
    simp only [actual_product, ha]
  have hfield : ∀ d : (Sigma D ⊕ J) →₀ ℕ,
      GeomPivotBasis.standard K m.toSyn (degree D J)
        (fun v => v.prod fun i n => η (a i) ^ n) d ↔ Standard A d := by
    intro d
    exact (GeomEvalTransfer.standard_of_eval_iff K B a η hη m.toSyn
      (degree D J) (vector x y) hv d).symm.trans (hA d)
  have heq : hilbert x y =
      (fun n => Nat.card {u : (Sigma D ⊕ J) → ℕ //
        Standard A u ∧ ∀ i, GeomBlocks.degree (block D J) u i = n i}) :=
    funext fun n => (hilbert_eq_card x y m n).trans (card n)
  rw [heq]
  refine hilbert_of_standard_cells (block D J) A (cap A) (le_cap A) ?_
  intro c _
  exact GeomFreeCells.free_card_le_five_of_block_degree hE m (block D J)
    (fun i => η (a i)) (degree D J) (fun _ => rfl) A hfield (cap A) (le_cap A) c

end Q476.GeomGraphHilbert
