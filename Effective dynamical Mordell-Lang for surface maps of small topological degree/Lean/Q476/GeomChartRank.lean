import Mathlib
import Q476.GeomGraphHilbert
import Q476.GeomProductPiece
import Q476.GeomProductTransfer
import Q476.GeomMonomials

/-!
# Q476. Three coordinate spaces in the chart field

The Hilbert function counts the evaluated monomials of a fixed multidegree.
Their span is the product of three powers. Embedding the coordinate algebra
in a field preserves its dimension in every degree.
-/

namespace Q476.GeomChartRank

open scoped Pointwise
open GeomGraphHilbert GeomMonomials

variable {E J : Type*} [Field E]
    {D : Fin 2 → Type*}

noncomputable def coordinateSpan (K : Type*) [Field K] [Algebra K E]
    (f : Sigma D ⊕ J → E) (i : Fin 3) : Submodule K E :=
  Submodule.span K (f '' {j | block D J j = i})

section Coordinates

variable (K : Type*) [Field K] [Algebra K E] (f : Sigma D ⊕ J → E)

theorem coordinateSpan_zero :
    coordinateSpan K f 0 =
      Submodule.span K (Set.range fun j : D 0 => f (Sum.inl ⟨0, j⟩)) := by
  unfold coordinateSpan
  apply congrArg (Submodule.span K)
  apply Set.ext
  intro z
  constructor
  · rintro ⟨i, hi, rfl⟩
    change block D J i = 0 at hi
    rcases i with ⟨i, j⟩ | j
    · fin_cases i
      · exact ⟨j, rfl⟩
      · simp [block] at hi
    · simp [block] at hi
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inl ⟨0, j⟩, rfl, rfl⟩

theorem coordinateSpan_one :
    coordinateSpan K f 1 =
      Submodule.span K (Set.range fun j : J => f (Sum.inr j)) := by
  unfold coordinateSpan
  apply congrArg (Submodule.span K)
  apply Set.ext
  intro z
  constructor
  · rintro ⟨i, hi, rfl⟩
    change block D J i = 1 at hi
    rcases i with ⟨i, j⟩ | j
    · fin_cases i <;> simp [block] at hi
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inr j, rfl, rfl⟩

theorem coordinateSpan_two :
    coordinateSpan K f 2 =
      Submodule.span K (Set.range fun j : D 1 => f (Sum.inl ⟨1, j⟩)) := by
  unfold coordinateSpan
  apply congrArg (Submodule.span K)
  apply Set.ext
  intro z
  constructor
  · rintro ⟨i, hi, rfl⟩
    change block D J i = 2 at hi
    rcases i with ⟨i, j⟩ | j
    · fin_cases i
      · simp [block] at hi
      · exact ⟨j, rfl⟩
    · simp [block] at hi
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inl ⟨1, j⟩, rfl, rfl⟩

end Coordinates

variable {K X : Type*} [Field K] [Algebra K E] [∀ i, Fintype (D i)] [Fintype J]
    (x : X → ∀ i, D i → K) (y : X → J → K)
    (B : Subalgebra K (X → K)) (a : Sigma D ⊕ J → B)
    (ha : ∀ i, (a i : X → K) = fun z => GeomLocal.coordinates (x z) (y z) i)
    (η : B →ₐ[K] E) (hη : Function.Injective η)

include ha hη in
theorem hilbert_eq_finrank (n : Fin 3 → ℕ) :
    hilbert x y n =
      Module.finrank K
        ↥((coordinateSpan K (fun j => η (a j)) 0) ^ n 0 *
         (coordinateSpan K (fun j => η (a j)) 1) ^ n 1 *
         (coordinateSpan K (fun j => η (a j)) 2) ^ n 2) := by
  have hv : vector x y = (fun d : (Sigma D ⊕ J) →₀ ℕ =>
      d.prod fun i m => (a i : X → K) ^ m) := by
    funext d
    simp only [actual_product, ha]
  have hn : (![n 0, n 1, n 2] : Fin 3 → ℕ) = n := by
    funext i
    fin_cases i <;> rfl
  unfold hilbert
  rw [values_eq_piece]
  change Module.finrank K (GeomPivotBasis.piece K (degree D J) (vector x y)
    ![n 0, n 1, n 2]) = _
  rw [hn, hv]
  change Module.finrank K (GeomPivotBasis.piece K
    (fun d : (Sigma D ⊕ J) →₀ ℕ => GeomBlocks.degree (block D J) d)
    (fun d => d.prod fun i m => (a i : X → K) ^ m) n) = _
  rw [GeomProductPiece.piece_eq_prod K (block D J) (fun j => (a j : X → K)) n,
    GeomProductTransfer.finrank_product_eval K B a η hη (block D J) n]
  have hprod :
      (∏ i : Fin 3, (coordinateSpan K (fun j => η (a j)) i) ^ n i) =
        (coordinateSpan K (fun j => η (a j)) 0) ^ n 0 *
        (coordinateSpan K (fun j => η (a j)) 1) ^ n 1 *
        (coordinateSpan K (fun j => η (a j)) 2) ^ n 2 := by
    rw [Fin.prod_univ_three] <;> simp only [mul_assoc]
  exact congrArg (fun P : Submodule K E => Module.finrank K P) hprod

include ha hη in
theorem hilbert_eq_finrank_ranges (n : Fin 3 → ℕ) :
    hilbert x y n = Module.finrank K
      ↥((Submodule.span K (Set.range fun j : D 0 => η (a (Sum.inl ⟨0, j⟩)))) ^ n 0 *
       (Submodule.span K (Set.range fun j : J => η (a (Sum.inr j)))) ^ n 1 *
       (Submodule.span K (Set.range fun j : D 1 => η (a (Sum.inl ⟨1, j⟩)))) ^ n 2) := by
  rw [hilbert_eq_finrank x y B a ha η hη n, coordinateSpan_zero, coordinateSpan_one,
    coordinateSpan_two]

end Q476.GeomChartRank
