import Q474.Decision.PrimitiveCoeff

/-! Transport entire lists of equations, preserving order and evaluation
at points of any extension field. -/
namespace Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta
noncomputable section
local notation "VPoly" => OAI.NumberTheory.EffectiveVojta.Poly

def EncodesPolys {K : Type} [Field K] {n : ℕ} (a : K)
    (ps : List (MvPolynomial (Fin n) K)) (qs : List VPoly) : Prop :=
  List.Forall₂ (fun p q => OAI.NumberTheory.EffectiveVojta.Poly.val q a n = p ∧
    ∀ t ∈ q, ∀ i ∈ t.1, i < n) ps qs

theorem effective_write_polys :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (n : ℕ), INPUT ps : List (MvPolynomial (Fin n) K),
        FIND qs : List VPoly, EncodesPolys a ps qs) := by
  eff_intro' K a rel hgen hr n ps
  unfold EncodesPolys
  eff_apply can_list_choose (MvPolynomial (Fin n) K) VPoly _ ps
  · eff
  eff_intro p _
  eff_apply effective_write_poly K a rel hgen hr n p <;> eff

theorem effective_read_poly :
    Can (ALL (K : Type) [Field K] [ERep K], fieldOps K ⟶ₑ
      INPUT (a : K) (n : ℕ) (q : VPoly),
        getE (OAI.NumberTheory.EffectiveVojta.Poly.val q a n)) := by
  eff_intro' K a n q
  eff_have : INPUT c : Coeff, getE (Coeff.eval c a)
  · eff_intro c
    eff_apply effective_coeff_eval K a c <;> eff
  unfold OAI.NumberTheory.EffectiveVojta.Poly.val
  eff

theorem effective_read_polys :
    Can (ALL (K : Type) [Field K] [ERep K], fieldOps K ⟶ₑ
      INPUT (a : K) (n : ℕ) (qs : List VPoly),
        getE (qs.map fun q => OAI.NumberTheory.EffectiveVojta.Poly.val q a n)) := by
  eff_intro' K a n qs
  eff_have : INPUT q : VPoly, getE (OAI.NumberTheory.EffectiveVojta.Poly.val q a n)
  · eff_intro q
    eff_apply effective_read_poly K a n q <;> eff
  eff

variable {K : Type} [Field K] {n : ℕ} {a : K}
    {ps : List (MvPolynomial (Fin n) K)} {qs : List VPoly}

theorem EncodesPolys.values (h : EncodesPolys a ps qs) :
    qs.map (fun q => OAI.NumberTheory.EffectiveVojta.Poly.val q a n) = ps := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,h.1,ih]

theorem EncodesPolys.eval_map (h : EncodesPolys a ps qs) {F : Type} [Field F]
    (f : K →+* F) (x : Fin n → F) :
    qs.map (fun q => OAI.NumberTheory.EffectiveVojta.Poly.eval q (f a) (List.ofFn x)) =
      ps.map (MvPolynomial.eval₂ f x) := by
  rw [← h.values,List.map_map]
  exact List.map_congr_left fun q _ => OAI.NumberTheory.EffectiveVojta.Poly.eval_ofFn' q a f x

theorem EncodesPolys.zeros (h : EncodesPolys a ps qs) {F : Type} [Field F]
    (f : K →+* F) (x : Fin n → F) :
    (∀ q ∈ qs, OAI.NumberTheory.EffectiveVojta.Poly.eval q (f a) (List.ofFn x) = 0) ↔
      ∀ p ∈ ps, MvPolynomial.eval₂ f x p = 0 := by
  rw [← h.values,List.forall_mem_map]
  simp only [OAI.NumberTheory.EffectiveVojta.Poly.eval_ofFn']

end
end Q474.Decision.FieldCode
