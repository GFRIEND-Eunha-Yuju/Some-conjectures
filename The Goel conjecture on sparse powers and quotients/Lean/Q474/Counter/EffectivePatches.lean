import Q474.Counter.EffectiveChart
import Q474.Counter.GraphContact

/-! Simultaneous exclusion over all standard projective patches. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision
open scoped Classical NumberField
namespace Q474.Counter

variable {K : Type} [Field K] {m n : ℕ}

def PatchBound (D : ℕ) (ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K))
    (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K) : Prop :=
  0 < D ∧ ∀ j, ChartBound D j (ps j) qs f

private theorem prod_pos_of_mem (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) : 0 < ds.prod := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h d List.mem_cons_self) (ih fun e he => h e (List.mem_cons_of_mem d he))

theorem patchBound_of_list {ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K)}
    {qs : List (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin n) K}
    {js : List (Fin m)} (hjs : ∀ j, j ∈ js) {ds : List ℕ}
    (hd : List.Forall₂ (fun j d => ChartBound d j (ps j) qs f) js ds) :
    PatchBound ds.prod ps qs f := by
  have hp : 0 < ds.prod := prod_pos_of_mem ds (by
    intro d hm
    obtain ⟨j,_,h⟩ := (match_of_forall₂ hd).2 d hm
    exact h.1)
  refine ⟨hp,?_⟩
  intro j
  obtain ⟨d,hm,h⟩ := (match_of_forall₂ hd).1 j (hjs j)
  exact ⟨hp,fun L _ _ e v hv => h.2 L e v (guard_of_dvd v (List.dvd_prod hm) hv)⟩

set_option maxHeartbeats 1400000 in
theorem effective_patchBound :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (n m : ℕ)
        (ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K))
        (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ∀ j, ChartZeros j (ps j) qs f),
      FIND D : ℕ, PatchBound D ps qs f) := by
  eff_intro' K a rel n m ps qs f hgen ha hr h
  eff_obtain ds hds := can_list_choose (Fin m) ℕ
    (fun j d => ChartBound d j (ps j) qs f) (List.ofFn (fun i : Fin m => i))
  · eff
  · eff_intro j _
    eff_apply effective_chartBound K a rel n m j (ps j) qs f hgen ha hr (h j) <;> eff
  eff_use ds.prod
  · eff
  exact patchBound_of_list (fun j => (List.mem_ofFn' _ _).mpr ⟨j,rfl⟩) hds

end Q474.Counter
