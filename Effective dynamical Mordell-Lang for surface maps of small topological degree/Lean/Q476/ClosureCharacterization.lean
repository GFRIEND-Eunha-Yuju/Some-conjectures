import Q476.ClosureMonic

/-!
# Algebraic closure and integrality from list codes
-/

namespace Q476.Algo.Closure

open Polynomial

theorem horner_of_monic {R : Type*} [Field R] (n : ℕ) (p : R[X])
    (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ cs : List R, cs.length = n ∧ ∀ x : R, p.eval x = horner x cs := by
  induction n generalizing p with
  | zero =>
    rw [hp.natDegree_eq_zero.mp hd]
    exact ⟨[], rfl, fun x => by simp [horner]⟩
  | succ n ih =>
    have hdiv : p.divX.natDegree = n := by
      simp [natDegree_divX_eq_natDegree_tsub_one, hd]
    have hm : p.divX.Monic := by
      change p.divX.coeff p.divX.natDegree = 1
      rw [hdiv, coeff_divX]
      have h : p.coeff p.natDegree = 1 := hp
      rw [hd] at h
      exact h
    obtain ⟨cs, hcs, he⟩ := ih p.divX hm hdiv
    refine ⟨p.coeff 0 :: cs, by rw [List.length_cons, hcs], ?_⟩
    intro x
    change p.eval x = p.coeff 0 + x * horner x cs
    rw [← he, add_comm]
    have identity := congrArg (Polynomial.eval x) (X_mul_divX_add p)
    rw [eval_add, eval_mul, eval_X, eval_C] at identity
    exact identity.symm

theorem closed_of_rootVal {R : Type*} [Field R]
    (h : ∀ cs : List R, ∃ x : R, rootVal x cs = 0) : IsAlgClosed R := by
  apply IsAlgClosed.of_exists_root R
  intro p hp hirr
  obtain ⟨cs, hd, he⟩ := horner_of_monic p.natDegree p hp rfl
  obtain ⟨x, hx⟩ := h cs
  refine ⟨x, (he x).trans ?_⟩
  cases cs with
  | nil =>
    have hpos := hp.natDegree_pos_of_not_isUnit hirr.not_isUnit
    exact False.elim (hpos.ne hd)
  | cons c cs => exact hx

private theorem lift_integral_list {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (cs : List R) (hc : ∀ c ∈ cs, IsIntegral K c) :
    ∃ ds : List (integralClosure K R), ds.map (algebraMap (integralClosure K R) R) = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨ds, hd⟩ := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨c, hc c (by simp)⟩ :: ds, ?_⟩
    rw [List.map_cons, hd] <;> rfl

theorem integral_rootVal {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (x : R) (cs : List R) (hc : ∀ c ∈ cs, IsIntegral K c) (hx : rootVal x cs = 0) :
    IsIntegral K x := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim x 0]
    exact isIntegral_zero (R := K) (B := R)
  cases cs with
  | nil =>
    change x = 0 at hx
    rw [hx]
    exact isIntegral_zero (R := K) (B := R)
  | cons c cs =>
    obtain ⟨ds, hd⟩ := lift_integral_list (c :: cs) hc
    obtain ⟨p, hp, _, he⟩ :=
      exists_horner_polynomial (algebraMap (integralClosure K R) R) ds
    apply isIntegral_trans (A := integralClosure K R) x
    refine ⟨p, hp, ?_⟩
    rw [he x, hd]
    exact hx

end Q476.Algo.Closure
