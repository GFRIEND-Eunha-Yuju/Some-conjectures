import Q472Search.Dispatch
import Q472Search.DoubleDecision

namespace Q472.Dispatch
open Q472.Spectrum Q472.FieldModel Q472.Arithmetic Q472.Presentation
open Q472Search

set_option maxHeartbeats 2800000

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) (x y : Fin d → ℤ)
    {r k s t : ℕ}
    (D : Branch.Data (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) A)
      (fun l => (x l : FieldModel.Spectrum.Scalars A B)) (Concrete.step A B) r k)
    (E : Branch.Data (FieldData.operator (K := FieldModel.Spectrum.Scalars A B) B)
      (fun l => (y l : FieldModel.Spectrum.Scalars A B)) (Concrete.step A B) s t)

def pair : Bool :=
  let F := Frame.standard A B
  if hl : Exp D.s then
    if hr : Exp E.s then
      Double.run A B x y D E (height F (Fintype.card (↥D.s ⊕ ↥E.s)))
    else mixed F B A y x E D hr
  else if hr : Exp E.s then mixed F A B x y D E hl
  else PolynomialCase.FromBranch.run A B x y D E (small _ hl) (small _ hr)

theorem pair_iff (hl : Branch.Separated D.s) (hr : Branch.Separated E.s) :
    pair A B x y D E = true ↔
      ∃ n m : ℕ, (A ^ (Concrete.step A B * (n + k) + r)).mulVec x =
        (B ^ (Concrete.step A B * (m + t) + s)).mulVec y := by
  let F := Frame.standard A B
  unfold pair
  dsimp only
  split
  · next hD =>
      split
      · next hE =>
          obtain ⟨i, hi⟩ := active D.s hD
          obtain ⟨j, hj⟩ := active E.s hE
          let σ : FieldModel.Spectrum.Scalars A B →+* ℂ :=
            (IsAlgClosed.lift : FieldModel.Spectrum.Scalars A B →ₐ[ℚ] ℂ).toRingHom
          exact Double.run_iff A B x y D E σ i j hi hj hl hr _
            (Executable.envelope_eq _ _ _).ge
      · next hE =>
          rw [mixed_iff F B A y x E D hE hD hl]
          rw [exists_comm]
          exact exists_congr fun _ => exists_congr fun _ => eq_comm
  · next hD =>
      split
      · next hE => exact mixed_iff F A B x y D E hD hE hr
      · next hE =>
          exact PolynomialCase.FromBranch.correctness A B x y D E (small _ hD) (small _ hE)

def solve (c : MatInstance d) (r s : ℕ) : Bool :=
  pair c.A c.B c.x c.y
    (Concrete.data c.A c.B c.A c.x r (Or.inl rfl))
    (Concrete.data c.A c.B c.B c.y s (Or.inr rfl))

theorem solve_iff (c : MatInstance d) (r s : ℕ) :
    solve c r s = true ↔ Prefix.Tail c r s :=
  pair_iff c.A c.B c.x c.y
    (Concrete.data c.A c.B c.A c.x r (Or.inl rfl))
    (Concrete.data c.A c.B c.B c.y s (Or.inr rfl))
    (Concrete.separated c.A c.B c.A c.x r (Or.inl rfl))
    (Concrete.separated c.A c.B c.B c.y s (Or.inr rfl))

def matrixDecision (c : MatInstance d) : Bool := Prefix.run solve c

theorem matrixDecision_iff (c : MatInstance d) :
    matrixDecision c = true ↔ ∃ n m : ℕ, c.Hit n m :=
  Prefix.run_iff solve solve_iff c

end Q472.Dispatch

#print axioms Q472.Dispatch.solve_iff
#print axioms Q472.Dispatch.matrixDecision_iff
