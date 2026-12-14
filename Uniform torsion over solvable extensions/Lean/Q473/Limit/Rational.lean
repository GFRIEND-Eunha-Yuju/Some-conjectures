import Mathlib

/-! The two passage-to-the-limit identifications in Section 6 of Q473. -/

namespace Q473.Limit

open Filter
open scoped Topology Pointwise

section Rational

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Clearing denominators on both sides of the lattice inclusions identifies
the entire rational image. No choice of an integral basis is required. -/
theorem range_eq_of_lattice_sandwich (T : Set V) (W : Submodule K V) (f : V →ₗ[K] V)
    {c : K} (hc : c ≠ 0) (hT : ∀ v : V, ∃ a : K, a ≠ 0 ∧ a • v ∈ T)
    (hlower : ∀ v : V, v ∈ W → v ∈ T → c • v ∈ f '' T)
    (hupper : f '' T ⊆ (W : Set V)) :
    LinearMap.range f = W := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a, ha, hav⟩ := hT v
    have h : f (a • v) ∈ W := hupper ⟨_, hav, rfl⟩
    rw [map_smul] at h
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using W.smul_mem a⁻¹ h
  · intro v hv
    obtain ⟨a, ha, hav⟩ := hT v
    obtain ⟨u, _, hu⟩ := hlower _ (W.smul_mem a hv) hav
    refine ⟨(c * a)⁻¹ • u, ?_⟩
    rw [map_smul, hu, smul_smul c a, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc ha),
      one_smul]

/-- The image bounds obtained with the lattice as a compact subtype suffice
to identify the range on the ambient vector space. -/
theorem range_eq_of_subtype_sandwich (T : Set V) (W : Submodule K V) (f : V →ₗ[K] V)
    {c : K} (hc : c ≠ 0) (hT : ∀ v : V, ∃ a : K, a ≠ 0 ∧ a • v ∈ T)
    (ev cT : ↥T → ↥T) (hev : ∀ t, (ev t : V) = f (t : V))
    (hcT : ∀ t, (cT t : V) = c • (t : V))
    (hlower : cT '' {t : ↥T | (t : V) ∈ W} ⊆ Set.range ev)
    (hupper : Set.range ev ⊆ {t : ↥T | (t : V) ∈ W}) :
    LinearMap.range f = W := by
  apply range_eq_of_lattice_sandwich T W f hc hT
  · intro v hv hvt
    obtain ⟨u, hu⟩ := hlower ⟨⟨v, hvt⟩, hv, rfl⟩
    refine ⟨u.val, u.property, ?_⟩
    rw [← hev, hu, hcT]
  · rintro _ ⟨v, hvt, rfl⟩
    have hv : (ev ⟨v, hvt⟩ : V) ∈ W := hupper ⟨⟨v, hvt⟩, rfl⟩
    rw [hev] at hv
    exact hv

end Rational

section Closed

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- A closed set is the intersection of any family of thickenings whose
errors contain zero and eventually lie in each neighbourhood of zero. -/
theorem iInter_add_eq_of_isClosed (S : Set V) (U : ℕ → Set V) (hS : IsClosed S)
    (h0 : ∀ n, (0 : V) ∈ U n)
    (hU : ∀ N ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, U n ⊆ N) :
    (⋂ n, S + U n) = S := by
  ext x
  constructor
  · intro hx
    by_contra h
    have hsub : Tendsto (fun y : V => x - y) (𝓝 0) (𝓝 x) := by
      have hc : Tendsto (fun _ : V => x) (𝓝 (0 : V)) (𝓝 x) := tendsto_const_nhds
      have hi : Tendsto (fun y : V => y) (𝓝 (0 : V)) (𝓝 0) := tendsto_id
      simpa only [sub_zero] using hc.sub hi
    have hN : {y : V | x - y ∈ Sᶜ} ∈ 𝓝 (0 : V) := hsub (hS.isOpen_compl.mem_nhds h)
    obtain ⟨n, hn⟩ := (hU _ hN).exists
    obtain ⟨s, hs, y, hy, heq⟩ := Set.mem_add.mp (Set.mem_iInter.mp hx n)
    have hout : x - y ∉ S := hn hy
    rw [← heq, add_sub_cancel_right] at hout
    exact hout hs
  · intro hx
    exact Set.mem_iInter.mpr fun n => Set.mem_add.mpr ⟨x, hx, 0, h0 n, add_zero x⟩

/-- Specialization to the sets `(W ∩ T) + ℓ^k • T` in the fixed-prime proof. -/
theorem iInter_lattice_thickening_eq {K : Type*} [Field K] [Module K V]
    (T : Set V) (W : Submodule K V) (ℓ : K) (h0 : (0 : V) ∈ T)
    (hclosed : IsClosed ((W : Set V) ∩ T))
    (hsmall : ∀ N ∈ 𝓝 (0 : V), ∀ᶠ k : ℕ in atTop, (ℓ ^ k) • T ⊆ N) :
    (⋂ k : ℕ, ((W : Set V) ∩ T) + (ℓ ^ k) • T) = (W : Set V) ∩ T := by
  refine iInter_add_eq_of_isClosed _ (fun k => (ℓ ^ k) • T) hclosed ?_ hsmall
  intro k
  exact ⟨0, h0, smul_zero _⟩

/-- Scalar powers tending to zero send a compact lattice uniformly into
each prescribed neighbourhood of zero. -/
theorem eventually_pow_smul_subset_of_isCompact {K : Type*} [Field K]
    [TopologicalSpace K] [Module K V] [ContinuousSMul K V]
    {T : Set V} (hT : IsCompact T) {ℓ : K}
    (hℓ : Tendsto (fun k : ℕ => ℓ ^ k) atTop (𝓝 0)) :
    ∀ N ∈ 𝓝 (0 : V), ∀ᶠ k : ℕ in atTop, (ℓ ^ k) • T ⊆ N := by
  intro N hN
  obtain ⟨M, hMN, hM, h0⟩ := mem_nhds_iff.mp hN
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp hT
  have hev : Continuous (fun p : K × ↥T => p.1 • (p.2 : V)) :=
    continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hclosed : IsClosed (Prod.fst '' ((fun p : K × ↥T => p.1 • (p.2 : V)) ⁻¹' Mᶜ)) :=
    isClosedMap_fst_of_compactSpace _ (hM.isClosed_compl.preimage hev)
  have havoid : (0 : K) ∉ Prod.fst '' ((fun p : K × ↥T => p.1 • (p.2 : V)) ⁻¹' Mᶜ) := by
    rintro ⟨⟨a, t⟩, ht, ha⟩
    change a = 0 at ha
    change a • (t : V) ∉ M at ht
    rw [ha, zero_smul] at ht
    exact ht h0
  have hevent : ∀ᶠ k : ℕ in atTop,
      ℓ ^ k ∉ Prod.fst '' ((fun p : K × ↥T => p.1 • (p.2 : V)) ⁻¹' Mᶜ) :=
    hℓ (hclosed.isOpen_compl.mem_nhds havoid)
  filter_upwards [hevent] with k hk
  rintro _ ⟨v, hv, rfl⟩
  apply hMN
  by_contra h
  exact hk ⟨(ℓ ^ k, ⟨v, hv⟩), h, rfl⟩

/-- The lattice thickenings are closed when viewed in the lattice. -/
theorem isClosed_subtype_thickening {K : Type*} [Field K] [Module K V]
    [T2Space V] [ContinuousConstSMul K V]
    (T : Set V) (W : Submodule K V) (ℓ : K) (hT : IsCompact T)
    (hclosed : IsClosed ((W : Set V) ∩ T)) (k : ℕ) :
    IsClosed ((Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T)) := by
  have hc : IsCompact ((W : Set V) ∩ T) :=
    hT.of_isClosed_subset hclosed Set.inter_subset_right
  exact (hc.add (IsCompact.smul (ℓ ^ k) hT)).isClosed.preimage continuous_subtype_val

/-- The thickenings decrease provided that the scalar preserves the lattice. -/
theorem antitone_subtype_thickening {K : Type*} [Field K] [Module K V]
    (T : Set V) (W : Submodule K V) (ℓ : K) (hstable : ∀ v ∈ T, ℓ • v ∈ T) :
    Antitone (fun k : ℕ =>
      (Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T)) := by
  apply antitone_nat_of_succ_le
  intro k x hx
  obtain ⟨w, hw, y, hy, heq⟩ := Set.mem_add.mp (Set.mem_preimage.mp hx)
  obtain ⟨v, hv, rfl⟩ := hy
  apply Set.mem_preimage.mpr
  refine Set.mem_add.mpr ⟨w, hw, ℓ ^ k • (ℓ • v), ⟨_, hstable v hv, rfl⟩, ?_⟩
  change w + ℓ ^ (k + 1) • v = (x : V) at heq
  rw [pow_succ, mul_smul] at heq
  exact heq

/-- The intersection inside the lattice is exactly the subtype cut out by W. -/
theorem iInter_subtype_thickening_eq {K : Type*} [Field K] [Module K V]
    (T : Set V) (W : Submodule K V) (ℓ : K) (h0 : (0 : V) ∈ T)
    (hclosed : IsClosed ((W : Set V) ∩ T))
    (hsmall : ∀ N ∈ 𝓝 (0 : V), ∀ᶠ k : ℕ in atTop, (ℓ ^ k) • T ⊆ N) :
    (⋂ k : ℕ, (Subtype.val : ↥T → V) ⁻¹' (((W : Set V) ∩ T) + (ℓ ^ k) • T)) =
      {t : ↥T | (t : V) ∈ W} := by
  rw [← Set.preimage_iInter, iInter_lattice_thickening_eq T W ℓ h0 hclosed hsmall]
  ext t
  exact ⟨fun ht => ht.1, fun ht => ⟨ht, t.property⟩⟩

end Closed

end Q473.Limit
