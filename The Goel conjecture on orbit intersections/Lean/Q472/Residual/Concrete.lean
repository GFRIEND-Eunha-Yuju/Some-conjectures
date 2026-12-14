import Q472.Residual.FieldReaders
import Q472.FieldModel.Concrete
import Q472.FieldModel.Cross

/-!
Vector coefficients are computed from the integral matrices, the starting
vector and the residue. Their semantic equation is valid for every complex
embedding of the computed field. For a fixed matching the scalar tests on
an affine line use exactly the stored power-basis coordinates.
-/

namespace Q472.Residual.Concrete

open Q472.FieldModel

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

def coefficients (C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
    (r : ℕ) (h : C = A ∨ C = B) :
    ↥(FieldModel.Concrete.data A B C x r h).s → List (Fin d → Spectrum.Scalars A B) :=
  fun i => VectorCode.pack (PolyCode.coord (FieldModel.Concrete.power A B C) i.val
    (Q472.Spectrum.Search.vectors (Spectrum.table A B C x r h) i.val)
    (Q472.Spectrum.Search.indices (Spectrum.table A B C x r h) i.val))

theorem coefficients_eq (C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
    (r : ℕ) (h : C = A ∨ C = B) :
    coefficients A B C x r h =
      Cross.vector (FieldModel.Concrete.data A B C x r h)
        (FieldModel.Concrete.power A B C) := rfl

theorem coefficients_eval (C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
    (r : ℕ) (h : C = A ∨ C = B) (σ : Spectrum.Scalars A B →+* ℂ)
    (i : ↥(FieldModel.Concrete.data A B C x r h).s) (n : ℕ) (l : Fin d) :
    (FieldModel.Concrete.data A B C x r h).vector σ i n l =
      σ (Vector.eval (coefficients A B C x r h i) n l) :=
  Cross.vector_eval (FieldModel.Concrete.data A B C x r h)
    (FieldModel.Concrete.power A B C) (FieldModel.Concrete.power_eq A B C) σ i n l

variable {I J : Type*}

/-- Evaluate the matched vector equations through their concrete integer
polynomial lists. Both slopes may have arbitrary sign. -/
theorem accepts_iff (indices : List I) (hall : ∀ i, i ∈ indices)
    (c : I → J → Spectrum.Scalars A B)
    (u : I → List (Fin d → Spectrum.Scalars A B))
    (v : J → List (Fin d → Spectrum.Scalars A B))
    (e : I ≃ J) (a b g h t : ℤ) :
    (Compile.line indices (fun i => FullMatch.scaled c u i (e i))
      (fun i => v (e i)) (FieldReaders.fs A B) a b g h).accepts t ↔
    0 ≤ a + b * t ∧ 0 ≤ g + h * t ∧
      ∀ i, c i (e i) • Vector.eval (u i) (a + b * t) = Vector.eval (v (e i)) (g + h * t) := by
  rw [Compile.accepts_iff _ _ _ _ _ _ _ _ _ hall (FieldReaders.hfs A B c u v e)]
  simp only [FullMatch.scaled, FullMatch.scale_eval]

end Q472.Residual.Concrete
