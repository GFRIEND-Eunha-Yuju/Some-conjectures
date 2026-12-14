import Mathlib

/-! Finite certificates for the local common denominator test. -/

namespace Q476.GeomKrull

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {d : ℕ}

/-- The module form of Krull intersection in R/I constructs a denominator
congruent to one modulo the maximal ideal. -/
theorem denominator_of_all_orders (p : Ideal R) [p.IsMaximal] (I : Ideal R) (x : R)
    (h : ∀ n : ℕ, x ∈ I ⊔ p ^ n) : ∃ u : R, u ∉ p ∧ u * x ∈ I := by
  have allOrders : Ideal.Quotient.mk I x ∈
      ⨅ n : ℕ, p ^ n • (⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h n)
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    have hb' : b • (1 : R ⧸ I) ∈ p ^ n • (⊤ : Submodule R (R ⧸ I)) :=
      Submodule.smul_mem_smul hb (by trivial)
    rw [Algebra.smul_def, mul_one] at hb'
    exact hb'
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff p (Ideal.Quotient.mk I x)).mp allOrders
  refine ⟨1 - r.val, ?_, ?_⟩
  · intro bad
    have one : (1 : R) ∈ p := by simpa using p.add_mem bad r.property
    exact (show (1 : R) ∉ p from p.primeCompl.one_mem) one
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_one, sub_mul, one_mul]
    rw [Algebra.smul_def] at hr
    exact sub_eq_zero.mpr hr.symm

/-- Failure at a point is witnessed by one coordinate and a finite jet. -/
theorem exists_finite_obstruction (p : Ideal R) [p.IsMaximal] (F : Fin d → R) (j : Fin d)
    (h : ¬ ∃ u : R, u ∉ p ∧ ∀ i, u * F i ∈ Ideal.span {F j}) :
    ∃ i : Fin d, ∃ N : ℕ, F i ∉ Ideal.span {F j} ⊔ p ^ N := by
  classical
  by_contra! hall
  choose u hu hmul using fun i =>
    denominator_of_all_orders p (Ideal.span {F j}) (F i) (hall i)
  let v : Fin d → p.primeCompl := fun i => ⟨u i, hu i⟩
  apply h
  refine ⟨(∏ i, v i).val, (∏ i, v i).property, ?_⟩
  intro i
  rw [← Finset.prod_erase_mul Finset.univ v (Finset.mem_univ i)]
  change (∏ k ∈ Finset.univ.erase i, v k).val * u i * F i ∈ Ideal.span {F j}
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (hmul i)

/-- The intersection of the ideal quotients by the coordinates. -/
def divisors (F : Fin d → R) (j : Fin d) : Ideal R where
  carrier := {u | ∀ i, u * F i ∈ Ideal.span {F j}}
  zero_mem' := by
    intro i
    simp
  add_mem' := by
    intro u v hu hv i
    rw [add_mul]
    exact Submodule.add_mem _ (hu i) (hv i)
  smul_mem' := by
    intro r u hu i
    change r * u * F i ∈ Ideal.span {F j}
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hu i)

/-- A single generating list tests the existence of a denominator at all points. -/
theorem exists_finite_divisors (F : Fin d → R) (j : Fin d) :
    ∃ l : List R, (∀ u ∈ l, ∀ i, u * F i ∈ Ideal.span {F j}) ∧
      ∀ p : Ideal R, (∃ u : R, u ∉ p ∧ ∀ i, u * F i ∈ Ideal.span {F j}) →
        ∃ u ∈ l, u ∉ p := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (divisors F j)
  refine ⟨s.toList, ?_, ?_⟩
  · intro u hu
    change u ∈ divisors F j
    rw [← hs]
    exact Submodule.subset_span (Finset.mem_toList.mp hu)
  · rintro p ⟨u, hu, hmul⟩
    by_contra! bad
    have le : divisors F j ≤ p := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro x hx
      exact bad x (Finset.mem_toList.mpr hx)
    exact hu (le hmul)

end Q476.GeomKrull
