import Q472.FieldModel.Jordan
import Q472.FieldModel.Labels
import Q472.FieldModel.VariableReadout

/-!
# Dispatch and time recovery from the computed table

The row at the second position of the chain with eigenvalue one reads
the integer time on every nonconstant polynomial branch.
-/

namespace Q472.FieldModel.Selected

open Q472.Spectrum
open Concrete

variable {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
  (r : ℕ) (h : C = A ∨ C = B)

def tag (hC : C = A ∨ C = B) : Labels.Tag (Spectrum.Scalars A B) :=
  Labels.classify (data A B C x r hC).s (data A B C x r hC).d

def row (hC : C = A ∨ C = B) (a : Spectrum.Scalars A B) (u : ℕ) :
    Fin d → Spectrum.Scalars A B :=
  RowSearch.find (power A B C)
    (Search.roots (Spectrum.table A B C x r hC))
    (Search.vectors (Spectrum.table A B C x r hC))
    (Search.indices (Spectrum.table A B C x r hC)) a u
    (Jordan.row_exists (data A B C x r hC) (power A B C) (power_eq A B C) a u)

theorem row_eq (a : Spectrum.Scalars A B) (u : ℕ) :
    row A B C x r h a u =
      Jordan.row (data A B C x r h) (power A B C) (power_eq A B C) a u := rfl

theorem exponential {a : Spectrum.Scalars A B}
    (ht : tag A B C x r h = .exponential a) :
    ¬ IsOfFinOrder ((data A B C x r h).base (Labels.selected (data A B C x r h) ht)) :=
  Labels.selected_infinite (data A B C x r h) (separated A B C x r h) ht

theorem polynomial (ht : tag A B C x r h = .polynomial) :
    (data A B C x r h).s = {1} ∧ 0 < (data A B C x r h).d 1 :=
  (Labels.polynomial_iff _ _).mp ht

theorem constant (ht : tag A B C x r h = .constant) :
    (data A B C x r h).s = ∅ ∨
      (data A B C x r h).s = {1} ∧ (data A B C x r h).d 1 = 0 :=
  (Labels.constant_iff _ _).mp ht

def unitIndex (ht : tag A B C x r h = .polynomial) : ↥(data A B C x r h).s :=
  ⟨1, by rw [(polynomial A B C x r h ht).1]; exact Finset.mem_singleton_self _⟩

theorem time_poly (ht : tag A B C x r h = .polynomial) :
    (∑ l, Polynomial.C (row A B C x r h 1 1 l) *
      (data A B C x r h).poly (unitIndex A B C x r h ht) l) = Polynomial.X := by
  let D := data A B C x r h
  have hd : 0 < D.d 1 := (polynomial A B C x r h ht).2
  have hm : 1 ∈ D.s := (unitIndex A B C x r h ht).property
  have hu : (1 : ℕ) < D.d 1 + 1 := Nat.succ_lt_succ hd
  refine Eq.trans (VariableReadout.weight_of_row
    (FieldData.operator (K := Spectrum.Scalars A B) C ^ step A B) 1
    (D.x 1) (D.d 1) (row A B C x r h 1 1) ⟨1, hu⟩ ?_)
    VariableReadout.weight_one
  intro i
  rw [row_eq]
  simpa only [ite_true] using
    Jordan.row_spec D (power A B C) (power_eq A B C) 1 1 1 hm i

theorem time_eval (ht : tag A B C x r h = .polynomial)
    (σ : Spectrum.Scalars A B →+* ℂ) (n : ℕ) :
    VariableReadout.reader σ (row A B C x r h 1 1)
      ((data A B C x r h).vector σ (unitIndex A B C x r h ht) n) = (n : ℂ) := by
  rw [VariableReadout.cross_eval, time_poly, Polynomial.eval_X, map_natCast]

end Q472.FieldModel.Selected
