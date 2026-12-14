import Q473.Height.Places

/-!
# Uniform constants for the regular coordinate ratios

Each exceptional place has its own topological space of local points.
On a chart we use continuous extensions of the individual ratios. Neither
the chart nor a coordinate attaining the maximum has to be fixed in advance.
-/

open Filter
open scoped Topology

namespace Q473.Height

variable {P V A D : Type*} [Finite D]

/-- Finitely many continuous functions on a neighborhood can all be
bounded on one smaller neighborhood, with the chart kept fixed. -/
theorem compact_coordinate_chart_bound {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s)
    (valid : X → A → Prop) (extension : X → A → D → ℝ)
    (hlocal : ∀ x ∈ s, ∃ a : A, (∀ᶠ y in 𝓝 x, valid y a) ∧
      ∀ j, ContinuousAt (fun y => extension y a j) x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ s, ∃ a, valid y a ∧ ∀ j, extension y a j ≤ C := by
  have h : ∀ x ∈ s, ∃ a : A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x,
      valid y a ∧ ∀ j, extension y a j ≤ c := by
    intro x hx
    obtain ⟨a, ha, hc⟩ := hlocal x hx
    obtain ⟨B, hB⟩ := (Set.finite_range (extension x a)).bddAbove
    refine ⟨a, B + 1, ha.and ?_⟩
    refine eventually_all.mpr fun j => ?_
    have hj : extension x a j ≤ B := hB ⟨j, rfl⟩
    have hlt : extension x a j < B + 1 :=
      lt_of_le_of_lt hj (lt_add_of_pos_right _ zero_lt_one)
    have ht : Tendsto (fun y => extension y a j) (𝓝 x) (𝓝 (extension x a j)) := hc j
    have hb : ∀ᶠ y in 𝓝 x, extension y a j < B + 1 :=
      ht (isOpen_Iio.mem_nhds (show extension x a j ∈ Set.Iio (B + 1) from hlt))
    exact hb.mono fun _ hy => hy.le
  obtain ⟨C, hC, hcover⟩ := compact_chart_bound hs
    (fun y a c => valid y a ∧ ∀ j, extension y a j ≤ c) h
  refine ⟨C, hC, ?_⟩
  intro y hy
  obtain ⟨a, c, hc, ha, hr⟩ := hcover y hy
  exact ⟨a, ha, fun j => (hr j).trans hc⟩

/-- Good places supply a chart with unit coordinates and zero charge.
At a bad place, only local continuity and pointwise agreement of the
regular extensions with the evaluated ratios are needed. The resulting
four properties are the bound fields of `Atlas.LocalFacts`. -/
theorem exists_regular_bounds (bad : Finset V) (admissible : P → Prop)
    (charge : P → V → A → ℝ) (ratio : P → V → A → D → ℝ)
    (hgood : ∀ v, v ∉ bad → ∀ p, admissible p → ∃ a,
      charge p v a = 0 ∧ ∀ j, ratio p v a j ≤ 1)
    (X : ↥bad → Type*) [∀ v, TopologicalSpace (X v)]
    (s : ∀ v, Set (X v)) (hs : ∀ v, IsCompact (s v))
    (point : ∀ v, P → X v) (hpoint : ∀ v p, admissible p → point v p ∈ s v)
    (valid : ∀ v, X v → A → Prop) (extension : ∀ v, X v → A → D → ℝ)
    (hlocal : ∀ v, ∀ x ∈ s v, ∃ a, (∀ᶠ y in 𝓝 x, valid v y a) ∧
      ∀ j, ContinuousAt (fun y => extension v y a j) x)
    (hagrees : ∀ v p, admissible p → ∀ a, valid v (point v p) a →
      ∀ j, ratio p v.val a j = extension v (point v p) a j)
    (hcharge : ∀ v, ∃ b : ℝ, ∀ p, admissible p → ∀ a, valid v (point v p) a →
      charge p v.val a ≤ b) :
    ∃ ratioBound penaltyBound : V → ℝ,
      (∀ v, 1 ≤ ratioBound v) ∧
      (∀ v, 0 ≤ penaltyBound v) ∧
      (∀ v, v ∉ bad → ratioBound v = 1 ∧ penaltyBound v = 0) ∧
      (∀ p, admissible p → ∀ v, ∃ a, charge p v a ≤ penaltyBound v ∧
        ∀ j, ratio p v a j ≤ ratioBound v) := by
  classical
  have h : ∀ v : V, ∃ C b : ℝ, 1 ≤ C ∧ 0 ≤ b ∧
      (v ∉ bad → C = 1 ∧ b = 0) ∧
      ∀ p, admissible p → ∃ a, charge p v a ≤ b ∧ ∀ j, ratio p v a j ≤ C := by
    intro v
    by_cases hv : v ∈ bad
    · let w : ↥bad := ⟨v, hv⟩
      obtain ⟨C, hC, hcover⟩ := compact_coordinate_chart_bound (hs w)
        (valid w) (extension w) (hlocal w)
      obtain ⟨b, hb⟩ := hcharge w
      refine ⟨C, max 0 b, hC, le_max_left _ _, fun hn => (hn hv).elim, ?_⟩
      intro p hp
      obtain ⟨a, ha, hr⟩ := hcover (point w p) (hpoint w p hp)
      refine ⟨a, (hb p hp a ha).trans (le_max_right _ _), ?_⟩
      intro j
      exact le_trans (hagrees w p hp a ha j).le (hr j)
    · refine ⟨1, 0, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro p hp
      obtain ⟨a, ha, hr⟩ := hgood v hv p hp
      exact ⟨a, ha.le, hr⟩
  choose C b hC hb hgoodBounds hbounds using h
  exact ⟨C, b, hC, hb, hgoodBounds, fun p hp v => hbounds v p hp⟩

end Q473.Height
