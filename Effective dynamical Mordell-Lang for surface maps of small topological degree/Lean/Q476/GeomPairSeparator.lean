import Mathlib
import Q476.AlgoVector
import Q476.GeomGraded

/-!
# Q476. Separators of prescribed bidegree on a graph of pairs

The first projection carries the separating equation. A coordinate that
is nonzero at the chosen point supplies the missing degree. The second
projection is unrestricted, even over contracted components.
-/

namespace Q476.GeomPairSeparator

open MvPolynomial Algo.VectorCert

variable {L : Type*} [Field L] {d : ℕ}

def firstIndex (d : ℕ) : Fin d ↪ Vars 1 d where
  toFun i := Sum.inl ⟨0, i⟩
  inj' := by
    intro i j h
    exact congrArg (fun a : Sigma (fun _ : Fin 1 => Fin d) => a.2) (Sum.inl.inj h)

/-- The embedding of the variables preserves the whole first degree
and gives zero exponent to every second coordinate. -/
theorem first_degrees (F : MvPolynomial (Fin d) L) {n : ℕ} (hF : F.IsHomogeneous n) :
    GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d)
      (rename (firstIndex d) F) ![n] 0 := by
  classical
  intro e he
  obtain ⟨v, hv, hcoeff⟩ :=
    coeff_rename_ne_zero (firstIndex d) F e (mem_support_iff.mp he)
  have embedded : v.embDomain (firstIndex d) = e :=
    (Finsupp.embDomain_eq_mapDomain (firstIndex d) v).trans hv
  rw [← embedded]
  constructor
  · intro i
    fin_cases i
    change (∑ j : Fin d, v.embDomain (firstIndex d) (firstIndex d j)) = n
    simp_rw [Finsupp.embDomain_apply_self]
    calc
      _ = ∑ j ∈ v.support, v j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
      _ = n := (hF.degree_eq_sum_deg_support (mem_support_iff.mpr hcoeff)).symm
  · refine Finset.sum_eq_zero fun j _ => ?_
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨i, h⟩
    change (Sum.inl ⟨0, i⟩ : Vars 1 d) = Sum.inr j at h
    cases h

theorem eval_first (F : MvPolynomial (Fin d) L) (x y : Fin d → L) :
    eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y)
      (rename (firstIndex d) F) = eval x F :=
  eval_rename (firstIndex d)
    (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y) F

theorem exists_separator (F : MvPolynomial (Fin d) L) {n N : ℕ}
    (hF : F.IsHomogeneous n) (degree : n ≤ N) (x₀ : Fin d → L)
    (hx₀ : x₀ ≠ 0) (h₀ : eval x₀ F ≠ 0) :
    ∃ (j : Fin d) (G : MvPolynomial (Vars 1 d) L),
      GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) G ![N] 0 ∧
      (∀ x y : Fin d → L,
        eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y) G =
          eval x F * x j ^ (N - n)) ∧
      (∀ y : Fin d → L,
        eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x₀] y) G ≠ 0) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx₀
  change x₀ j ≠ 0 at hj
  have padded : (F * X j ^ (N - n)).IsHomogeneous N := by
    simpa only [Nat.add_sub_of_le degree] using
      hF.mul (isHomogeneous_X_pow (R := L) j (N - n))
  refine ⟨j, rename (firstIndex d) (F * X j ^ (N - n)), first_degrees _ padded, ?_, ?_⟩
  · intro x y
    rw [eval_first, map_mul, map_pow, eval_X]
  · intro y
    rw [eval_first, map_mul, map_pow, eval_X]
    exact mul_ne_zero h₀ (pow_ne_zero _ hj)

/-- Vanishing on any specified set of first coordinates is preserved
simultaneously for all second coordinates. -/
theorem exists_vanishing_separator (F : MvPolynomial (Fin d) L) {n N : ℕ}
    (hF : F.IsHomogeneous n) (degree : n ≤ N) (x₀ : Fin d → L)
    (hx₀ : x₀ ≠ 0) (h₀ : eval x₀ F ≠ 0)
    (S : Set (Fin d → L)) (vanish : ∀ x ∈ S, eval x F = 0) :
    ∃ G : MvPolynomial (Vars 1 d) L,
      GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) G ![N] 0 ∧
      (∀ x ∈ S, ∀ y : Fin d → L,
        eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y) G = 0) ∧
      (∀ y : Fin d → L,
        eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x₀] y) G ≠ 0) := by
  obtain ⟨j, G, hG, formula, nonzero⟩ := exists_separator F hF degree x₀ hx₀ h₀
  refine ⟨G, hG, ?_, nonzero⟩
  intro x hx y
  rw [formula, vanish x hx, zero_mul]

end Q476.GeomPairSeparator
