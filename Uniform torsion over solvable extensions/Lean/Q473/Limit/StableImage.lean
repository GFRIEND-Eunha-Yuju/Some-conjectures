import Mathlib
import Q473.Limit.Assembly
import Q473.Limit.Image
import Q473.Limit.Reduction

/-! The compactness argument after a finite-index subgroup and its invariant
subspace have been obtained. -/

namespace Q473.Limit

open Filter
open scoped Topology Pointwise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The lattice at depth k, viewed as a subset of the original integral lattice. -/
def thickening (T : Set V) (W : Submodule K V) (ℓ : K) (k : ℕ) : Set ↥T :=
  (Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T)

/-- Once the limit subgroup has an invariant subspace after restriction to a
closed subgroup of finite index, the uniform lattice bound for the original
groups realizes that subspace as the image of one member of the compact family.
The exponent in the lattice bound is allowed to depend on the index bound. -/
theorem exists_image_of_stabilized_reductions
    [TopologicalSpace K] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
    [ContinuousSMul K V] {F : Type*} [TopologicalSpace F] [CompactSpace F]
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {A R : ℕ → Type*} [∀ k, Group (A k)] [∀ k, Finite (A k)]
    [∀ k, SMul (A k) (R k)]
    (T : Set V) [SMul G ↥T] (W : Submodule K V) (ℓ : K)
    (hT : IsCompact T) (hopen : T ∈ 𝓝 (0 : V))
    (hclosed : IsClosed ((W : Set V) ∩ T)) (hstable : ∀ v ∈ T, ℓ • v ∈ T)
    (hne : ℓ ≠ 0) (hℓ : Tendsto (fun k : ℕ => ℓ ^ k) atTop (𝓝 0))
    (ρ : ∀ k, G →* A k) (π : ∀ k, ↥T → R k)
    (hanti : Antitone fun k => (ρ k).ker)
    (hker : ∀ k, IsClosed ((ρ k).ker : Set G))
    (hsep : ∀ g : G, (∀ k, ρ k g = 1) → g = 1)
    (heqv : ∀ k g x, π k (g • x) = ρ k g • π k x)
    (hcong : ∀ k (x y : ↥T), π k x = π k y ↔ ∃ t ∈ T, (x : V) = (y : V) + ℓ ^ k • t)
    (H : ℕ → Subgroup G) (L : Subgroup G) (hL : IsClosed (L : Set G))
    (hstab : ∀ k, ∀ᶠ i in atTop, (H i).map (ρ k) = L.map (ρ k))
    (J : Subgroup L) [J.FiniteIndex] (hJ : IsClosed (J : Set L))
    (hW : ∀ g ∈ J.map L.subtype, Set.MapsTo (g • ·)
      {t : ↥T | (t : V) ∈ W} {t : ↥T | (t : V) ∈ W})
    (f : F → V →ₗ[K] V) (ev : F → ↥T → ↥T)
    (hev : Continuous (Function.uncurry ev))
    (heval : ∀ u t, (ev u t : V) = f u (t : V))
    (hbound : ∀ N : ℕ, ∃ b : ℕ, ∀ (i : ℕ) (D : Subgroup G), D ≤ H i →
      0 < D.relIndex (H i) → D.relIndex (H i) ≤ N → ∀ k : ℕ,
      (∀ g ∈ D, Set.MapsTo (g • ·) (thickening T W ℓ k) (thickening T W ℓ k)) →
      ∃ u, (∀ x ∈ thickening T W ℓ k, ∃ y, (ev u y : V) = ℓ ^ b • (x : V)) ∧
        Set.range (ev u) ⊆ thickening T W ℓ k) :
    ∃ u, LinearMap.range (f u) = W := by
  obtain ⟨a, _, hle, hindex, hmap⟩ := exists_uniform_congruence_level
    ρ hanti hker hsep H L hL hstab J hJ
  obtain ⟨b, hb⟩ := hbound (Nat.card (A a))
  have hpow (n : ℕ) (x : ↥T) : ℓ ^ n • (x : V) ∈ T := by
    induction n with
    | zero => simpa only [pow_zero, one_smul] using x.property
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hstable _ ih
  let c : ↥T → ↥T := fun x => ⟨ℓ ^ b • (x : V), hpow b x⟩
  refine exists_exact_rational_image T W ℓ hT hopen hclosed hstable hne hℓ
    f ev hev heval a b c (fun _ => rfl) ?_
  intro k hak
  obtain ⟨i, hi⟩ := (hmap k hak).exists
  have hpos : 0 < (H i ⊓ (ρ a).ker).relIndex (H i) := by
    rw [relIndex_inf_ker_eq_card_map]
    exact Nat.card_pos
  have hs := stable_saturation_of_map_eq (L ⊓ (ρ a).ker) (H i ⊓ (ρ a).ker)
    (ρ k) hi (π k) (heqv k) {t : ↥T | (t : V) ∈ W}
    (fun g hg => hW g (hle hg))
  rw [saturation_eq_thickening (k := k) T W ℓ (π k) (hcong k)] at hs
  obtain ⟨u, hlo, hup⟩ := hb i _ inf_le_left hpos (hindex i) k hs
  refine ⟨u, ?_, hup⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := hlo x hx
  exact ⟨y, Subtype.ext hy⟩

end Q473.Limit
