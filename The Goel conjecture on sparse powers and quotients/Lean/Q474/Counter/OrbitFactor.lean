import Q474.Counter.Binomial
import Q474.Counter.Initial
import Q474.Counter.Orbit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Extracting a simple factor from an orbit without assuming unique factorization. -/

namespace Q474.Counter

open scoped BigOperators

theorem exists_exponent_one_of_squarefree {D ι : Type*} [CommMonoid D] [Fintype ι]
    {c : D} (hc : IsUnit c) (f : ι → D) (e : ι → ℕ)
    (hs : Squarefree (c * ∏ i, f i ^ e i))
    (hn : ¬ IsUnit (c * ∏ i, f i ^ e i)) :
    ∃ i, e i = 1 := by
  classical
  by_contra he
  have hu (i : ι) : IsUnit (f i ^ e i) := by
    by_cases hzero : e i = 0
    · rw [hzero, pow_zero]
      exact isUnit_one
    have hne : e i ≠ 1 := fun h => he ⟨i, h⟩
    have hi : f i ^ e i ∣ ∏ j, f j ^ e j :=
      Finset.dvd_prod_of_mem (fun j => f j ^ e j) (Finset.mem_univ i)
    have hd : (f i) ^ 2 ∣ c * ∏ j, f j ^ e j :=
      dvd_mul_of_dvd_right ((pow_dvd_pow (f i) (by omega : 2 ≤ e i)).trans hi) c
    rw [pow_two] at hd
    exact (hs (f i) hd).pow _
  apply hn
  apply hc.mul
  suffices ∀ s : Finset ι, IsUnit (∏ i ∈ s, f i ^ e i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnit_one
  | @insert i s h ih => rw [Finset.prod_insert h]; exact (hu i).mul ih

variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]
  [NoZeroDivisors (AddMonoidAlgebra K A)]

/-- The exposed pair gives a nonunit squarefree initial form. Its factorization
is obtained by applying the same weight to every factor. -/
theorem orbit_factor_exponent_one (G : Type*) [Group G] [Fintype G]
    [DistribMulAction G A] {κ ι : Type*} [Fintype κ] [Fintype ι]
    (coord : κ → A →+ ℤ) (F : AddMonoidAlgebra K A)
    (sep : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (trans : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, ∃ g : G, g • x = y)
    (hcard : 1 < F.coeff.support.card)
    {c : AddMonoidAlgebra K A} (hc : IsUnit c)
    (f : ι → AddMonoidAlgebra K A) (e : ι → ℕ)
    (hF : F = c * ∏ i, f i ^ e i) : ∃ i, e i = 1 := by
  obtain ⟨w, x, y, hx, hy, hxy, hw, hmax⟩ :=
    orbit_exposed_pair G coord F.coeff.support sep trans hcard
  obtain ⟨i, hi⟩ := sep x hx y hy hxy
  have hcx := Finsupp.mem_support_iff.mp hx
  have hcy := Finsupp.mem_support_iff.mp hy
  have hpart := weightInitial_exposed_pair F w hx hy hxy hw hmax
  have hs : Squarefree (weightInitial w F) := by
    rw [hpart]
    exact binomial_squarefree (coord i) hi hcx hcy
  have hn : ¬ IsUnit (weightInitial w F) := by
    rw [hpart]
    exact binomial_not_isUnit (coord i) hi hcx hcy
  rw [hF, map_mul, map_prod] at hs hn
  simp only [map_pow] at hs hn
  exact exists_exponent_one_of_squarefree (hc.map (weightInitial w))
    (fun j => weightInitial w (f j)) e hs hn

end Q474.Counter
