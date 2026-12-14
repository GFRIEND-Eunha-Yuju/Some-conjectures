import Mathlib

/-!
# Compact limits of stabilized finite-level images

The ambient compact space may be a matrix group or a module. The target
sets need no topology. For finite stabilized images closedness of their
inverse images follows from closedness of each fiber.
-/

open Filter Set

namespace Q473.Limit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {Y : ℕ → Type*} {ρ : ∀ k, X → Y k}
  {S : ℕ → Set X} {T : ∀ k, Set (Y k)}

/-- Every stabilized point at a given level lifts to a single point
meeting the stabilized condition at every level. -/
theorem image_limit_eq_of_closed
    (hclosed : ∀ k, IsClosed (ρ k ⁻¹' T k))
    (hfiber : ∀ k y, IsClosed {x | ρ k x = y})
    (hstab : ∀ k, ∀ᶠ i in atTop, ρ k '' S i = T k) (k : ℕ) :
    ρ k '' {x | ∀ a, ρ a x ∈ T a} = T k := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx k
  intro y hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstab k)
  have hlift : ∀ i : ℕ, ∃ x ∈ S (max N i), ρ k x = y := by
    intro i
    change y ∈ ρ k '' S (max N i)
    rw [hN _ (le_max_left N i)]
    exact hy
  choose v hv heq using hlift
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map v atTop)
  have hcluster : MapClusterPt x atTop v := hx
  refine ⟨x, ?_, (hfiber k y).mem_of_mapClusterPt hcluster (Eventually.of_forall heq)⟩
  intro a
  apply (hclosed a).mem_of_mapClusterPt hcluster
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hstab a)
  refine eventually_atTop.2 ⟨M, fun i hi => ?_⟩
  change ρ a (v i) ∈ T a
  rw [← hM (max N i) (hi.trans (le_max_right N i))]
  exact Set.mem_image_of_mem _ (hv i)

/-- The compatible-tower case of the compact lifting result. -/
theorem image_limit_eq
    (_hcompat : ∀ ⦃a k : ℕ⦄, a ≤ k → ∀ ⦃x y : X⦄, ρ k x = ρ k y → ρ a x = ρ a y)
    (hclosed : ∀ k, IsClosed (ρ k ⁻¹' T k))
    (hfiber : ∀ k y, IsClosed {x | ρ k x = y})
    (hstab : ∀ k, ∀ᶠ i in atTop, ρ k '' S i = T k) (k : ℕ) :
    ρ k '' {x | ∀ a, ρ a x ∈ T a} = T k :=
  image_limit_eq_of_closed hclosed hfiber hstab k

/-- Finite images of reduction maps need only the closed fiber condition. -/
theorem image_limit_eq_of_finite
    (hfinite : ∀ k, (T k).Finite)
    (hfiber : ∀ k y, IsClosed {x | ρ k x = y})
    (hstab : ∀ k, ∀ᶠ i in atTop, ρ k '' S i = T k) (k : ℕ) :
    ρ k '' {x | ∀ a, ρ a x ∈ T a} = T k := by
  refine image_limit_eq_of_closed (ρ := ρ) (T := T) (S := S) ?_ hfiber hstab k
  intro a
  have heq : ρ a ⁻¹' T a = ⋃ y ∈ T a, {x | ρ a x = y} := by
    ext x
    simp
  rw [heq]
  exact (hfinite a).isClosed_biUnion fun y _ => hfiber a y

/-- The group form used after diagonal extraction. The limiting subgroup
is the full intersection of the inverse images of the prescribed groups. -/
theorem exists_closed_subgroup_limit
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]
    (π : ∀ k, G →* K k) (H : ℕ → Subgroup G) (J : ∀ k, Subgroup (K k))
    (hfiber : ∀ k y, IsClosed {x | π k x = y})
    (hstab : ∀ k, ∀ᶠ i in atTop, (H i).map (π k) = J k) :
    ∃ L : Subgroup G, IsClosed (L : Set G) ∧ (∀ k, L.map (π k) = J k) ∧
      ∀ x, x ∈ L ↔ ∀ k, π k x ∈ J k := by
  let L : Subgroup G := {
    carrier := {x | ∀ k, π k x ∈ J k}
    one_mem' := fun k => by rw [map_one]; exact (J k).one_mem
    mul_mem' := fun {x y} hx hy k => by
      rw [map_mul]
      exact (J k).mul_mem (hx k) (hy k)
    inv_mem' := fun {x} hx k => by
      rw [map_inv]
      exact (J k).inv_mem (hx k)
  }
  have hclosed (k : ℕ) : IsClosed ((π k) ⁻¹' (J k : Set (K k))) := by
    have heq : (π k) ⁻¹' (J k : Set (K k)) = ⋃ y ∈ (J k : Set (K k)), {x | π k x = y} := by
      ext x
      simp
    rw [heq]
    exact (Set.toFinite _).isClosed_biUnion fun y _ => hfiber k y
  refine ⟨L, ?_, ?_, fun _ => Iff.rfl⟩
  · have heq : (L : Set G) = ⋂ k, (π k) ⁻¹' (J k : Set (K k)) := by
      ext x
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [heq]
    exact isClosed_iInter hclosed
  · intro k
    apply SetLike.coe_injective
    refine image_limit_eq_of_closed (Y := K) (ρ := fun a => ⇑(π a))
      (S := fun i => (H i : Set G)) (T := fun a => (J a : Set (K a)))
      hclosed hfiber ?_ k
    intro a
    exact (hstab a).mono fun _ h => congrArg (fun A : Subgroup (K a) => (A : Set (K a))) h

/-- A stabilized sequence of vectors has a simultaneous lift. -/
theorem exists_point_limit {v : ℕ → X} {t : ∀ k, Y k}
    (hfiber : ∀ k y, IsClosed {x | ρ k x = y})
    (hstab : ∀ k, ∀ᶠ i in atTop, ρ k (v i) = t k) :
    ∃ x, ∀ k, ρ k x = t k := by
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map v atTop)
  have hcluster : MapClusterPt x atTop v := hx
  exact ⟨x, fun k => (hfiber k (t k)).mem_of_mapClusterPt hcluster (hstab k)⟩

/-- If the levels separate points, stabilization forces convergence of
the entire sequence, without another extraction. -/
theorem tendsto_point_limit {v : ℕ → X} {x : X}
    (hfiber : ∀ k y, IsClosed {z | ρ k z = y})
    (hsep : ∀ z, (∀ k, ρ k z = ρ k x) → z = x)
    (hstab : ∀ k, ∀ᶠ i in atTop, ρ k (v i) = ρ k x) :
    Tendsto v atTop (nhds x) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro z hz
  exact hsep z fun k => (hfiber k (ρ k x)).mem_of_mapClusterPt hz (hstab k)

end Q473.Limit
