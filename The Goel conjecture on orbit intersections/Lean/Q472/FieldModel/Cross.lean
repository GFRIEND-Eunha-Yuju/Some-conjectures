import Q472.FieldModel.Jordan
import Q472.FieldModel.PolyCode
import Q472.FieldModel.VariableReadout
import Q472.FieldModel.VectorCode

/-!
# Polynomial codes at both ends of a proposed matching

The procedures return scalar coefficient lists, packed vector coefficients,
and the constant ratio. The complex embedding occurs only in the semantics
used by the height argument.
-/

namespace Q472.FieldModel.Cross

open Q472.Spectrum

variable {d : ℕ} {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {A B : Module.End K (Fin d → K)} {z w : Fin d → K} {M r k N s t : ℕ}
    (D : Branch.Data A z M r k) (T : Matrix (Fin d) (Fin d) K) (hT : T.toLin' = A ^ M)

def coord (i : ↥D.s) (l : Fin d) : List K :=
  PolyCode.coord T i.val (D.x i.val) (D.d i.val) l

include hT in
theorem coord_spec (i : ↥D.s) (l : Fin d) :
    Lists.poly (coord D T i l) = D.poly i l := by
  rw [coord, PolyCode.coord_spec, hT]
  rfl

def vector (i : ↥D.s) : List (Fin d → K) :=
  VectorCode.pack (coord D T i)

include hT in
theorem vector_eval (σ : K →+* ℂ) (i : ↥D.s) (n : ℕ) (l : Fin d) :
    D.vector σ i n l = σ (Q472.Residual.Vector.eval (vector D T i) (n : ℤ) l) := by
  rw [vector, VectorCode.pack_eval, coord_spec D T hT]
  rfl

variable [Encodable (Fin d → K)]

noncomputable def reader (σ : K →+* ℂ) (i : ↥D.s) : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
  VariableReadout.reader σ (Jordan.row D T hT i.val 0)

theorem normalized (σ : K →+* ℂ) (i : ↥D.s) (n : ℕ) :
    reader D T hT σ i (D.vector σ i n) = 1 := by
  rw [reader, VariableReadout.cross_eval, Jordan.normalized, Polynomial.eval_one, map_one]

theorem off_diagonal (σ : K →+* ℂ) (i j : ↥D.s) (hji : j ≠ i) (n : ℕ) :
    reader D T hT σ i (D.vector σ j n) = 0 := by
  rw [reader, VariableReadout.cross_eval, Jordan.off_diagonal D T hT i j hji,
    Polynomial.eval_zero, map_zero]

variable (E : Branch.Data B w N s t) (S : Matrix (Fin d) (Fin d) K) (hS : S.toLin' = B ^ N)

def cross (i : ↥D.s) (j : ↥E.s) : List K :=
  PolyCode.combine (Jordan.row D T hT i.val 0) (coord E S j)

include hS in
theorem cross_spec (i : ↥D.s) (j : ↥E.s) :
    Lists.poly (cross D T hT E S i j) =
      ∑ l, Polynomial.C (Jordan.row D T hT i.val 0 l) * E.poly j l := by
  rw [cross, PolyCode.combine_spec]
  simp only [coord_spec E S hS]

include hS in
theorem cross_eval (σ : K →+* ℂ) (i : ↥D.s) (j : ↥E.s) (n : ℕ) :
    reader D T hT σ i (E.vector σ j n) =
      σ ((Lists.poly (cross D T hT E S i j)).eval (n : K)) := by
  rw [cross_spec D T hT E S hS, reader, VariableReadout.cross_eval]

def ratio (i : ↥D.s) (j : ↥E.s) : K :=
  Lists.eval (cross D T hT E S i j) 0

theorem ratio_spec (i : ↥D.s) (j : ↥E.s) :
    ratio D T hT E S i j = (Lists.poly (cross D T hT E S i j)).eval 0 :=
  Lists.eval_eq _ _

end Q472.FieldModel.Cross
