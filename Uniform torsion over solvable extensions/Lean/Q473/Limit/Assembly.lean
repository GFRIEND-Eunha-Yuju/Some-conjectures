import Mathlib
import Q473.Limit.Diagonal
import Q473.Limit.Compact
import Q473.Limit.Derived
import Q473.Limit.Kernel
import Q473.Limit.Group

/-! The compact subgroup and the nonvanishing limit vector of Section 6. -/

open Filter
open scoped Topology

namespace Q473.Limit

variable {G : Type*} [Group G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

/-- A single subsequence works at all levels. Nonvanishing is detected at
the first reduction and the derived length is the same throughout. -/
theorem exists_stabilized_action
    [TopologicalSpace G] [CompactSpace G]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    {V : ℕ → Type*} [∀ k, Finite (V k)] [∀ k, MulAction (K k) (V k)]
    (ρ : ∀ k, G →* K k) (π : ∀ k, X → V k)
    (hg : ∀ k y, IsClosed {x | ρ k x = y})
    (hx : ∀ k y, IsClosed {x | π k x = y})
    (sep : ∀ x y, (∀ k, π k x = π k y) → x = y)
    (eqv : ∀ k g x, π k (g • x) = ρ k g • π k x)
    (H : ℕ → Subgroup G) (v : ℕ → X) (zero : X) (h : ℕ)
    (hprim : ∀ i, π 1 (v i) ≠ π 1 zero)
    (hfix : ∀ k, ∀ᶠ i in atTop, ∀ g : (H i).map (ρ k),
      g ∈ Subgroup.derivedSeries ((H i).map (ρ k)) h →
      (g : K k) • π k (v i) = π k (v i)) :
    ∃ (φ : ℕ → ℕ) (L : Subgroup G) (x : X), StrictMono φ ∧
      IsClosed (L : Set G) ∧ π 1 x ≠ π 1 zero ∧ x ≠ zero ∧
      Tendsto (fun i => v (φ i)) atTop (𝓝 x) ∧
      (∀ k, ∀ᶠ i in atTop, (H (φ i)).map (ρ k) = L.map (ρ k)) ∧
      (∀ k, ∀ᶠ i in atTop, π k (v (φ i)) = π k x) ∧
      ∀ g ∈ Subgroup.derivedSeries L h, (g : G) • x = x := by
  obtain ⟨φ, J, y, hφ, hs⟩ := exists_stabilizing_subgroups_vectors
    (G := K) (V := V) (fun i k => (H i).map (ρ k)) (fun i k => π k (v i))
  obtain ⟨L, hL, hJ, _⟩ := exists_closed_subgroup_limit ρ (fun i => H (φ i)) J hg
    (fun k => (hs k).mono fun _ hi => hi.1)
  obtain ⟨x, hy⟩ := exists_point_limit (ρ := π) (v := fun i => v (φ i)) (t := y) hx
    (fun k => (hs k).mono fun _ hi => hi.2)
  have hgroups : ∀ k, ∀ᶠ i in atTop, (H (φ i)).map (ρ k) = L.map (ρ k) :=
    fun k => (hs k).mono fun _ hi => hi.1.trans (hJ k).symm
  have hvectors : ∀ k, ∀ᶠ i in atTop, π k (v (φ i)) = π k x :=
    fun k => (hs k).mono fun _ hi => hi.2.trans (hy k).symm
  have hnonzero : π 1 x ≠ π 1 zero := by
    obtain ⟨i, hi⟩ := (hvectors 1).exists
    exact fun he => hprim (φ i) (hi.trans he)
  have hlim := tendsto_point_limit (ρ := π) (v := fun i => v (φ i)) (x := x)
    hx (fun z => sep z x) hvectors
  refine ⟨φ, L, x, hφ, hL, hnonzero, fun he => hnonzero (congrArg (π 1) he),
    hlim, hgroups, hvectors, ?_⟩
  exact derived_fixes_of_stabilized_levels L ρ π sep eqv
    (Hn := fun i => H (φ i)) (vn := fun i => v (φ i)) hgroups hvectors
    (fun k => hφ.tendsto_atTop.eventually (hfix k))

/-- The index bound is chosen after passing to the limit subgroup. A single
coarse level works for all later layers and all sufficiently late terms at each
such layer. -/
theorem exists_uniform_congruence_level [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (ρ : ∀ k, G →* K k)
    (hanti : Antitone fun k => (ρ k).ker)
    (hclosed : ∀ k, IsClosed ((ρ k).ker : Set G))
    (hsep : ∀ g : G, (∀ k, ρ k g = 1) → g = 1)
    (H : ℕ → Subgroup G) (L : Subgroup G) (hL : IsClosed (L : Set G))
    (hstab : ∀ k, ∀ᶠ i in atTop, (H i).map (ρ k) = L.map (ρ k))
    (J : Subgroup L) [J.FiniteIndex] (hJ : IsClosed (J : Set L)) :
    ∃ a : ℕ, 0 < a ∧ L ⊓ (ρ a).ker ≤ J.map L.subtype ∧
      (∀ i, (H i ⊓ (ρ a).ker).relIndex (H i) ≤ Nat.card (K a)) ∧
      ∀ k, a ≤ k → ∀ᶠ i in atTop,
        (H i ⊓ (ρ a).ker).map (ρ k) = (L ⊓ (ρ a).ker).map (ρ k) := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  let ψ : ∀ k, L →* K k := fun k => (ρ k).comp L.subtype
  have ha : Antitone fun k => (ψ k).ker :=
    fun _ _ h _ hg => hanti h hg
  have hc : ∀ k, IsClosed ((ψ k).ker : Set L) :=
    fun k => (hclosed k).preimage continuous_subtype_val
  have hs : ∀ g : L, (∀ k, ψ k g = 1) → g = 1 :=
    fun g hg => Subtype.ext (hsep g.val hg)
  obtain ⟨a, hpos, hle⟩ := exists_pos_ker_le_of_closed_finiteIndex ψ ha hc hs J hJ
  refine ⟨a, hpos, ?_, fun i => relIndex_inf_ker_le_card (H i) (ρ a), ?_⟩
  · intro g hg
    exact ⟨⟨g, hg.1⟩, hle (show (⟨g, hg.1⟩ : L) ∈ (ψ a).ker from hg.2), rfl⟩
  · intro k hak
    exact (hstab k).mono fun i hi =>
      map_inf_ker_eq (H i) L (ρ a) (ρ k) (hanti hak) hi

end Q473.Limit
