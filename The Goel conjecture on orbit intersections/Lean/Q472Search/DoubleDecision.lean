import Q472Search.Double
import Q472.Prefix
namespace Q472.Double
open Q472.FieldModel Q472.Spectrum
open Q472.Arithmetic.Readout Q472.Spectral
set_option maxHeartbeats 2400000
variable {d : ℕ} {K : Type} [Field K] [NumberField K]
    (A B : Matrix (Fin d) (Fin d) ℤ) (x y : Fin d → ℤ)
    {M r k N s t : ℕ}

def test (M r k N s t n m : ℕ) : Bool :=
  decide ((A ^ (M * (n + k) + r)).mulVec x = (B ^ (N * (m + t) + s)).mulVec y)

theorem test_expansion
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) M r k)
    (E : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) N s t)
    (σ : K →+* ℂ) (n m : ℕ) :
    test A B x y M r k N s t n m = true ↔
      (∑ l, term (roots σ D.base) (D.vector σ) n l) =
        ∑ l, term (roots σ E.base) (E.vector σ) m l := by
  rw [test, decide_eq_true_eq, ← D.mapped_expansion σ n, ← E.mapped_expansion σ m]
  rw [FieldData.operator_pow_apply, FieldData.operator_pow_apply]
  simp only [funext_iff, σ.injective.eq_iff, Int.cast_inj]

variable
    (D : Branch.Data (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) A)
      (fun l => (x l : FieldModel.Spectrum.Scalars A B)) (Concrete.step A B) r k)
    (E : Branch.Data (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) B)
      (fun l => (y l : FieldModel.Spectrum.Scalars A B)) (Concrete.step A B) s t)

def action (C : Matrix (Fin d) (Fin d) ℤ) :
    Module.End (FieldModel.Spectrum.Scalars A B) (Fin d → FieldModel.Spectrum.Scalars A B) where
  toFun := (C.map (Int.castRingHom (FieldModel.Spectrum.Scalars A B))).mulVec
  map_add' := (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) C).map_add
  map_smul' := (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) C).map_smul

def run (height : ℕ) : Bool :=
  let T := Concrete.power A B A
  let S := Concrete.power A B B
  let bound := limit A B (U := action A B A) (V := action A B B) D E T S
    (Concrete.power_eq A B A) (Concrete.power_eq A B B) height
  Decision.Solver.solve (test A B x y (Concrete.step A B) r k (Concrete.step A B) s t)
    (plan A B (U := action A B A) (V := action A B B) D E T S (Concrete.power_eq A B A) bound)

theorem run_iff (σ : FieldModel.Spectrum.Scalars A B →+* ℂ)
    (i : ↥D.s) (j : ↥E.s) (hi : i.val ≠ 1) (hj : j.val ≠ 1)
    (hl : Branch.Separated D.s) (hr : Branch.Separated E.s)
    (height : ℕ)
    (hh : Q472Search.envelope (Fintype.card (↥D.s ⊕ ↥E.s))
      (Arithmetic.Frame.standard A B).n
      (Arithmetic.Discriminant.bound (Arithmetic.Frame.standard A B)) ≤ height) :
    run A B x y D E height = true ↔
      ∃ n m : ℕ, (A ^ (Concrete.step A B * (n + k) + r)).mulVec x =
        (B ^ (Concrete.step A B * (m + t) + s)).mulVec y := by
  have h := valid A B D E (Concrete.power A B A) (Concrete.power A B B)
    (Concrete.power_eq A B A) (Concrete.power_eq A B B) σ i j hi hj hl hr height hh
    (test A B x y (Concrete.step A B) r k (Concrete.step A B) s t)
    (test_expansion A B x y D E σ)
  exact (Decision.Solver.solve_iff _ _ h).trans (by simp only [test, decide_eq_true_eq])

end Q472.Double

#print axioms Q472.Double.run_iff
