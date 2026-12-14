import Q472.FieldModel.Concrete
import Q472.FieldModel.RowExistence

/-!
# Effective rows for arbitrary Jordan slots

The test compares the row on every member of every primary chain. It
therefore also handles the case where the requested index is absent.
-/

namespace Q472.FieldModel.Jordan

open Q472.Spectrum

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
    [Encodable (ι → K)] {A : Module.End K (ι → K)} {z : ι → K} {M r k : ℕ}
    (D : Branch.Data A z M r k) (T : Matrix ι ι K) (hT : T.toLin' = A ^ M)

include hT in
theorem row_exists (a : K) (u : ℕ) :
    ∃ row, RowSearch.check T D.s D.x D.d a u row = true := by
  apply RowExistence.exists_row
  rw [hT]
  exact D.terminal

def row (a : K) (u : ℕ) : ι → K :=
  RowSearch.find T D.s D.x D.d a u (row_exists D T hT a u)

theorem row_spec (a : K) (u : ℕ) (b : K) (hb : b ∈ D.s) (j : Fin (D.d b + 1)) :
    (∑ l, row D T hT a u l * ((A ^ M - b • 1) ^ j.val) (D.x b) l) =
      if j.val = u then (if b = a then 1 else 0) else 0 := by
  have he := (RowSearch.check_iff T D.s D.x D.d a u _).mp
    (RowSearch.find_spec T D.s D.x D.d a u (row_exists D T hT a u)) b hb j
  simp only [Verify.chain_eq, hT] at he
  exact he

theorem read_constant (a : K) (i : ↥D.s) :
    (∑ l, Polynomial.C (row D T hT a 0 l) * D.poly i l) =
      Polynomial.C (if i.val = a then (1 : K) else 0) := by
  unfold Branch.Data.poly
  apply PolynomialOrbit.read_poly
  intro j
  exact row_spec D T hT a 0 i.val i.property j

theorem normalized (i : ↥D.s) :
    (∑ l, Polynomial.C (row D T hT i.val 0 l) * D.poly i l) = 1 := by
  rw [read_constant]
  simp

theorem off_diagonal (i j : ↥D.s) (hji : j ≠ i) :
    (∑ l, Polynomial.C (row D T hT i.val 0 l) * D.poly j l) = 0 := by
  have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
  rw [read_constant]
  simp [hne]

end Q472.FieldModel.Jordan
