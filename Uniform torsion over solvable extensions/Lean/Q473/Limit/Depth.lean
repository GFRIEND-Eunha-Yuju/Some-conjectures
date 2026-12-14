import Mathlib

/-! Passage from variable torsion exponents to eventual fixation at every fixed level. -/

open Filter

namespace Q473.Limit

variable {G : Type*} [Group G]

/-- A derived element of the finite-level image lifts at the same derived index. -/
theorem exists_derived_preimage {J : Type*} [Group J] (H : Subgroup G)
    (ρ : G →* J) (h : ℕ) (y : H.map ρ)
    (hy : y ∈ Subgroup.derivedSeries (H.map ρ) h) :
    ∃ x ∈ Subgroup.derivedSeries H h, ρ (x : G) = (y : J) := by
  let f : H →* H.map ρ := (ρ.comp H.subtype).codRestrict (H.map ρ)
    (fun x => ⟨x.val, x.property, rfl⟩)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx, he⟩ := z.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  obtain ⟨x, hx, he⟩ := Subgroup.derivedSeries_le_map_derivedSeries hf h hy
  exact ⟨x, hx, congrArg (fun z : H.map ρ => (z : J)) he⟩

variable {X : Type*} [MulAction G X] {K V : ℕ → Type*}
    [∀ k, Group (K k)] [∀ k, MulAction (K k) (V k)]

/-- When the depth tends to infinity, fixation at that depth descends to
every fixed level for all sufficiently large indices. -/
theorem derived_fixes_eventually_of_depth (ρ : ∀ k, G →* K k) (π : ∀ k, X → V k)
    (eqv : ∀ k g x, π k (g • x) = ρ k g • π k x)
    (compat : ∀ ⦃k n : ℕ⦄, k ≤ n → ∀ ⦃x y : X⦄, π n x = π n y → π k x = π k y)
    (H : ℕ → Subgroup G) (v : ℕ → X) (h : ℕ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (fixed : ∀ i, ∀ g ∈ Subgroup.derivedSeries (H i) h,
      π (n i) ((g : G) • v i) = π (n i) (v i)) :
    ∀ k, ∀ᶠ i in atTop, ∀ g : (H i).map (ρ k),
      g ∈ Subgroup.derivedSeries ((H i).map (ρ k)) h →
      (g : K k) • π k (v i) = π k (v i) := by
  intro k
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with i hi
  intro g hg
  obtain ⟨x, hx, he⟩ := exists_derived_preimage (H i) (ρ k) h g hg
  rw [← he, ← eqv]
  exact compat hi (fixed i x hx)

/-- Equivalent input from the image at the native level of each vector. -/
theorem derived_fixes_eventually_of_image_depth (ρ : ∀ k, G →* K k) (π : ∀ k, X → V k)
    (eqv : ∀ k g x, π k (g • x) = ρ k g • π k x)
    (compat : ∀ ⦃k n : ℕ⦄, k ≤ n → ∀ ⦃x y : X⦄, π n x = π n y → π k x = π k y)
    (H : ℕ → Subgroup G) (v : ℕ → X) (h : ℕ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (fixed : ∀ i, ∀ g : (H i).map (ρ (n i)),
      g ∈ Subgroup.derivedSeries ((H i).map (ρ (n i))) h →
      (g : K (n i)) • π (n i) (v i) = π (n i) (v i)) :
    ∀ k, ∀ᶠ i in atTop, ∀ g : (H i).map (ρ k),
      g ∈ Subgroup.derivedSeries ((H i).map (ρ k)) h →
      (g : K k) • π k (v i) = π k (v i) := by
  apply derived_fixes_eventually_of_depth ρ π eqv compat H v h n hn
  intro i g hg
  rw [eqv]
  let f : H i →* (H i).map (ρ (n i)) :=
    ((ρ (n i)).comp (H i).subtype).codRestrict ((H i).map (ρ (n i)))
      (fun x => ⟨x.val, x.property, rfl⟩)
  exact fixed i (f g) (Subgroup.map_derivedSeries_le_derivedSeries f h ⟨g, hg, rfl⟩)

end Q473.Limit
