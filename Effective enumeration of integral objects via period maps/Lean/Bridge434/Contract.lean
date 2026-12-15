import JacSpecialize
import PatchTest
import OAI.NumberTheory.Transcendence.Eff.ListOps

open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta (Coeff Poly)
open MvPolynomial Bridge434.Jac

namespace Q478.External
set_option maxHeartbeats 900000

def contractStep (j : ℕ) (p : List ℕ × Coeff) : List ℕ × Coeff :=
  if j = 0 then (p.1, (0,1) :: p.2) else (j.pred :: p.1, p.2)

def contractTerm (p : List ℕ × RatCode) : List ℕ × Coeff :=
  p.1.foldr contractStep ([], [p.2])

def contractPoly (p : PolyCode RatCode) : Poly := p.map contractTerm

theorem contractPoly_computable : Computable contractPoly := by
  apply eff_iff_computable.mp
  unfold contractPoly contractTerm contractStep
  eff

variable {K : Type} [Field K] [NumberField K] (α : K) (n : ℕ)

private noncomputable def symb (K : Type) [Field K] (n j : ℕ) : MvPolynomial (Fin n) K :=
  if h : j < n then X ⟨j,h⟩ else 0

private theorem contract_mono (w : List ℕ) (r : RatCode) :
    C (OAI.NumberTheory.EffectiveVojta.Coeff.eval (contractTerm (w,r)).2 α) *
      ((contractTerm (w,r)).1.map (symb K n)).prod =
    specAt α n (C (decodeRat r) * (w.map (symb ℚ (n+1))).prod) := by
  induction w with
  | nil =>
    simp [contractTerm, OAI.NumberTheory.EffectiveVojta.Coeff.eval, decodeRat, specAt]
  | cons j w ih =>
    change C (OAI.NumberTheory.EffectiveVojta.Coeff.eval
      (contractStep j (contractTerm (w,r))).2 α) *
      ((contractStep j (contractTerm (w,r))).1.map (symb K n)).prod = _
    rw [List.map_cons, List.prod_cons, mul_left_comm, map_mul, ← ih]
    cases j with
    | zero =>
      simp [contractStep, OAI.NumberTheory.EffectiveVojta.Coeff.eval, symb, decodeRat, mul_assoc]
    | succ j =>
      have hs : specAt α n (symb ℚ (n+1) (j+1)) = symb K n j := by
        by_cases hj : j < n
        · simpa [symb, hj] using specAt_succ_var α n ⟨j,hj⟩
        · simp [symb, hj]
      rw [hs]
      simp [contractStep, mul_left_comm]

theorem contractPoly_val (p : PolyCode RatCode) :
    (contractPoly p).val α n = specAt α n (decodePoly decodeRat (n+1) p) := by
  induction p with
  | nil => simp [contractPoly, Poly.val, decodePoly]
  | cons t ts ih =>
    obtain ⟨w,r⟩ := t
    simp only [contractPoly, Poly.val, decodePoly, List.map_cons, List.sum_cons, map_add] at ih ⊢
    exact congrArg₂ (· + ·) (contract_mono α n w r) ih

#print axioms contractPoly_val
end Q478.External

