import Q472.FieldModel.Spectrum
import Q472.Spectrum.Readers

/-!
# Constructing the active primary family

All computational components of the data are projections of the finite
table. The existence theorem for the semantic decomposition is used only
to prove the two equations required by the structure.
-/

namespace Q472.FieldModel.Concrete

open Q472.Spectrum

variable {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
  (r : ℕ) (h : C = A ∨ C = B)

def step (A B : Matrix (Fin d) (Fin d) ℤ) : ℕ :=
  Integer.step (Model.dimension A B)

def power (A B C : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) (Spectrum.Scalars A B) :=
  (C.map (Int.castRingHom (Spectrum.Scalars A B))) ^ step A B

theorem power_eq : (power A B C).toLin' =
    FieldData.operator (K := Spectrum.Scalars A B) C ^ step A B :=
  Matrix.toLin'_pow _ _

def data (hC : C = A ∨ C = B) :
    Branch.Data (FieldData.operator (K := Spectrum.Scalars A B) C)
      (fun l => (x l : Spectrum.Scalars A B)) (step A B) r (Fintype.card (Fin d)) where
  s := Search.roots (Spectrum.table A B C x r hC)
  x := Search.vectors (Spectrum.table A B C x r hC)
  d := Search.indices (Spectrum.table A B C x r hC)
  sum_eq := by
    obtain ⟨D, hs, hx, _, _, _⟩ := Spectrum.table_spec A B C x r hC
    rw [← hs, ← hx]
    exact D.sum_eq
  terminal := by
    obtain ⟨D, hs, hx, hd, _, _⟩ := Spectrum.table_spec A B C x r hC
    rw [← hs, ← hx, ← hd]
    exact D.terminal

theorem separated : Branch.Separated (data A B C x r h).s := by
  obtain ⟨D, hs, _, _, hsep, _⟩ := Spectrum.table_spec A B C x r h
  rw [hs] at hsep
  exact hsep

theorem ratio_infinite (i j : ↥(data A B C x r h).s) (hij : i ≠ j) :
    ¬ IsOfFinOrder ((data A B C x r h).base i / (data A B C x r h).base j) :=
  (data A B C x r h).ratio_infinite (separated A B C x r h) i j hij

theorem base_infinite (i : ↥(data A B C x r h).s) (hi : i.val ≠ 1) :
    ¬ IsOfFinOrder ((data A B C x r h).base i) :=
  (data A B C x r h).base_infinite (separated A B C x r h) i hi

theorem expansion (n : ℕ) (l : Fin d) :
    ((((C ^ (step A B * (n + Fintype.card (Fin d)) + r)).mulVec x) l : ℤ) :
      Spectrum.Scalars A B) =
      ∑ i : ↥(data A B C x r h).s,
        ((data A B C x r h).base i : Spectrum.Scalars A B) ^ n *
          ((data A B C x r h).poly i l).eval (n : Spectrum.Scalars A B) := by
  have he := (data A B C x r h).expansion n l
  rw [FieldData.operator_pow_apply] at he
  exact he

end Q472.FieldModel.Concrete
