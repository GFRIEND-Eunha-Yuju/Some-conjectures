import Q474.Geometry.Euler

/-!
The no-cancellation step for divisors of zero logarithmic discrepancy.
Here the vector space can be the function field, and the invariant subspace
can be the maximal ideal of the valuation ring viewed in that field.
-/

namespace Q474.Geometry

variable {K V ι κ : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Project an eigenvector sum one coordinate at a time. Integrality of
weights and characteristic zero allow us to keep the filter in the lattice. -/
theorem project_integer_weight
    (W : Submodule K V) (T : κ → V →ₗ[K] V)
    (stable : ∀ k v, v ∈ W → T k v ∈ W)
    (weight : ι → κ → ℤ) (term : ι → V)
    (eigen : ∀ k i, T k (term i) = (weight i k : K) • term i)
    (s : Finset ι) (hs : ∑ i ∈ s, term i ∈ W)
    (a : κ → ℤ) (coords : Finset κ) :
    ∑ i ∈ s with ∀ k ∈ coords, weight i k = a k, term i ∈ W := by
  classical
  induction coords using Finset.induction_on with
  | empty => simpa using hs
  | @insert k coords hk ih =>
    have step := weightPart_mem W (T k) (stable k) (fun i => (weight i k : K))
      (s.filter (fun i => ∀ j ∈ coords, weight i j = a j))
      term (eigen k) ih (a k : K)
    simpa only [Finset.filter_filter, Int.cast_inj, Finset.forall_mem_insert, and_comm]
      using step

/-- If the coordinate Euler operators preserve W, distinct lattice
characters cannot cancel modulo W. -/
theorem individual_term_mem [Fintype κ]
    (W : Submodule K V) (T : κ → V →ₗ[K] V)
    (stable : ∀ k v, v ∈ W → T k v ∈ W)
    (weight : ι → κ → ℤ) (distinct : Function.Injective weight)
    (term : ι → V)
    (eigen : ∀ k i, T k (term i) = (weight i k : K) • term i)
    (s : Finset ι) (hs : ∑ i ∈ s, term i ∈ W) (i : ι) (hi : i ∈ s) :
    term i ∈ W := by
  classical
  have part := project_integer_weight W T stable weight term eigen s hs
    (weight i) Finset.univ
  simp only [Finset.sum_filter] at part
  rw [Finset.sum_eq_single i] at part
  · simpa using part
  · intro j _ hji
    exact if_neg (fun h => hji (distinct (funext (fun k => h k (Finset.mem_univ k)))))
  · exact fun h => (h hi).elim

/-- After dividing by a monomial attaining the smallest order, one term
is a unit. Thus the normalized equation cannot vanish on the divisor. -/
theorem normalized_sum_not_mem [Fintype κ]
    (W : Submodule K V) (T : κ → V →ₗ[K] V)
    (stable : ∀ k v, v ∈ W → T k v ∈ W)
    (weight : ι → κ → ℤ) (distinct : Function.Injective weight)
    (term : ι → V)
    (eigen : ∀ k i, T k (term i) = (weight i k : K) • term i)
    (s : Finset ι) (unitTerm : ∃ i ∈ s, term i ∉ W) :
    ∑ i ∈ s, term i ∉ W := by
  obtain ⟨i, hi, hu⟩ := unitTerm
  exact fun hs => hu (individual_term_mem W T stable weight distinct term eigen s hs i hi)

end Q474.Geometry
