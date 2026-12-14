import Mathlib

/-!
# Escaping closed loci and bounded heights

The rational points are parametrized by a type `P`. Only their images in
the ambient space are required to be closed points. A prescribed open
can impose finitely many regularity and nonvanishing conditions from the
first term of the sequence.
-/

namespace Q473.Height

open Filter

variable {X P ι : Type*} [TopologicalSpace X] [IrreducibleSpace X]

/-- Shrink a nonempty open to avoid finitely many proper closed loci. -/
theorem exists_open_avoiding_finite
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (bad : ι → Set X) (closed : ∀ i, IsClosed (bad i))
    (proper : ∀ i, bad i ≠ Set.univ) {s : Set ι} (hs : s.Finite) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ i ∈ s, x ∉ bad i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨U, hU, hne, Set.Subset.rfl, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨V, hV, hVne, hVU, havoid⟩ := ih
    have hcompl : (bad i)ᶜ.Nonempty := by
      by_contra hempty
      apply proper i
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hempty ⟨x, hx⟩
    refine ⟨V ∩ (bad i)ᶜ, hV.inter (closed i).isOpen_compl,
      nonempty_preirreducible_inter hV (closed i).isOpen_compl hVne hcompl,
      fun _ hx => hVU hx.1, ?_⟩
    intro x hx j hj
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact hx.2
    · exact havoid x hx.1 j hj

/-- A dense family of closed points with finite height sublevels contains
points of arbitrarily large height in each nonempty open. -/
theorem exists_large_height_in_open [Nontrivial X]
    {point : P → X} (dense : DenseRange point)
    (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (height : P → ℝ) (northcott : ∀ B : ℝ, {p | height p ≤ B}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (B : ℝ) :
    ∃ p, point p ∈ U ∧ B < height p := by
  have proper : ∀ p, ({point p} : Set X) ≠ Set.univ := by
    intro p heq
    obtain ⟨x, hx⟩ := exists_ne (point p)
    have hmem : x ∈ ({point p} : Set X) := heq.symm ▸ Set.mem_univ x
    exact hx (Set.mem_singleton_iff.mp hmem)
  obtain ⟨V, hV, hVne, hVU, havoid⟩ :=
    exists_open_avoiding_finite hU hne (fun p => {point p}) closedPoint proper (northcott B)
  obtain ⟨_, hx, p, rfl⟩ := dense_iff_inter_open.mp (show Dense (Set.range point) from dense)
    V hV hVne
  refine ⟨p, hVU hx, lt_of_not_ge ?_⟩
  intro hp
  exact havoid (point p) hx p hp (Set.mem_singleton _)

/-- The sequence stays in the chosen open, eventually avoids each member
of an arbitrary countable family of proper closed sets, and has height
strictly larger than its index. The index type may be empty. -/
theorem exists_escaping_sequence [Nontrivial X] [Countable ι]
    {point : P → X} (dense : DenseRange point)
    (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (height : P → ℝ) (northcott : ∀ B : ℝ, {p | height p ≤ B}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (bad : ι → Set X) (closed : ∀ i, IsClosed (bad i))
    (proper : ∀ i, bad i ≠ Set.univ) :
    ∃ u : ℕ → P, (∀ n, point (u n) ∈ U) ∧
      (∀ i, ∀ᶠ n in atTop, point (u n) ∉ bad i) ∧
      (∀ n : ℕ, (n : ℝ) < height (u n)) ∧
      Tendsto (fun n => height (u n)) atTop atTop := by
  obtain ⟨code, hinj⟩ := Countable.exists_injective_nat ι
  have stage (n : ℕ) : ∃ p, point p ∈ U ∧ (n : ℝ) < height p ∧
      ∀ i, code i < n → point p ∉ bad i := by
    have finite : (code ⁻¹' (↑(Finset.range n) : Set ℕ)).Finite :=
      (Finset.range n).finite_toSet.preimage hinj.injOn
    obtain ⟨V, hV, hVne, hVU, havoid⟩ :=
      exists_open_avoiding_finite hU hne bad closed proper finite
    obtain ⟨p, hp, hgt⟩ :=
      exists_large_height_in_open dense closedPoint height northcott hV hVne n
    refine ⟨p, hVU hp, hgt, fun i hi => havoid (point p) hp i ?_⟩
    exact Finset.mem_range.mpr hi
  choose u hu hgt havoid using stage
  refine ⟨u, hu, ?_, hgt, ?_⟩
  · intro i
    exact (eventually_gt_atTop (code i)).mono fun n hn => havoid n i hn
  · refine tendsto_atTop.2 fun B => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt B
    exact (eventually_ge_atTop m).mono fun n hn =>
      (hm.le.trans (Nat.cast_le.mpr hn)).trans (hgt n).le

end Q473.Height
