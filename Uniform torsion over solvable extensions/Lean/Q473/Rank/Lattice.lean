import Mathlib

/-!
The integral and reduced image estimates of Lemma 4.
The geometric input is the pair of isogeny identities, injectivity of
multiplication by ℓⁿ on the source, and the order of the cokernel of α.
The subgroup at finite level is the kernel of the reduction of q.
-/

noncomputable section

namespace Q473.Rank

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The submodule of multiples of a given natural number. -/
def multipleLattice (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) : Submodule R M :=
  LinearMap.range (m • (LinearMap.id : M →ₗ[R] M))

theorem mem_multipleLattice_iff {m : ℕ} {x : M} :
    x ∈ multipleLattice R M m ↔ ∃ y : M, m • y = x := by
  rw [multipleLattice, LinearMap.mem_range]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]

/-- Reduction of a linear map on the two quotients by multiples of m. -/
def torsionReduction (m : ℕ) (f : M →ₗ[R] N) :
    (M ⧸ multipleLattice R M m) →ₗ[R] (N ⧸ multipleLattice R N m) :=
  (multipleLattice R M m).mapQ (multipleLattice R N m) f (by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_multipleLattice_iff.mp hx
    change f (m • y) ∈ multipleLattice R N m
    exact mem_multipleLattice_iff.mpr ⟨f y, (map_nsmul f m y).symm⟩)

theorem torsionReduction_mk (m : ℕ) (f : M →ₗ[R] N) (x : M) :
    torsionReduction m f ((multipleLattice R M m).mkQ x) =
      (multipleLattice R N m).mkQ (f x) := rfl

/-- The full preimage of the kernel at level m is the image of the reverse map. -/
theorem preimage_reduced_kernel {m : ℕ} (q : M →ₗ[R] N) (q' : N →ₗ[R] M)
    (hcancel : Function.Injective (fun x : M => m • x))
    (hleft : ∀ x, q' (q x) = m • x) (hright : ∀ y, q (q' y) = m • y) :
    (LinearMap.ker (torsionReduction m q)).comap (multipleLattice R M m).mkQ =
      LinearMap.range q' := by
  ext x
  change torsionReduction m q ((multipleLattice R M m).mkQ x) = 0 ↔
    x ∈ LinearMap.range q'
  rw [torsionReduction_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_multipleLattice_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, hcancel ?_⟩
    change m • q' y = m • x
    rw [← map_nsmul, hy, hleft]
  · rintro ⟨y, rfl⟩
    exact ⟨y, (hright y).symm⟩

/-- A prime-power index ≤ C forces ℓ^(log_ℓ C) times every target vector
to belong to the image. Only the inequality 1 < ℓ is needed. -/
theorem multiple_mem_range_of_cokernel_card {ℓ C a : ℕ} (α : M →ₗ[R] N)
    (hℓ : 1 < ℓ) (hcard : Nat.card (N ⧸ LinearMap.range α) = ℓ ^ a)
    (hbound : ℓ ^ a ≤ C) (y : N) :
    (ℓ ^ Nat.log ℓ C) • y ∈ LinearMap.range α := by
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range α)).mp
  rw [← Submodule.mkQ_apply, map_nsmul]
  obtain ⟨k, hk⟩ := pow_dvd_pow ℓ (Nat.le_log_of_pow_le hℓ hbound)
  rw [hk, ← hcard, mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]

/-- Integral sandwich for the specific endomorphism q' ∘ α. -/
theorem lattice_image_bounds {ℓ n C a : ℕ} (q : M →ₗ[R] N) (q' : N →ₗ[R] M)
    (α : M →ₗ[R] N) (hℓ : 1 < ℓ)
    (hcancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (hleft : ∀ x, q' (q x) = (ℓ ^ n) • x) (hright : ∀ y, q (q' y) = (ℓ ^ n) • y)
    (hcard : Nat.card (N ⧸ LinearMap.range α) = ℓ ^ a) (hbound : ℓ ^ a ≤ C)
    (Λ : Submodule R M)
    (hΛ : Λ = (LinearMap.ker (torsionReduction (ℓ ^ n) q)).comap
      (multipleLattice R M (ℓ ^ n)).mkQ) :
    (∀ x ∈ Λ, (ℓ ^ Nat.log ℓ C) • x ∈ LinearMap.range (q'.comp α)) ∧
      LinearMap.range (q'.comp α) ≤ Λ := by
  rw [hΛ, preimage_reduced_kernel q q' hcancel hleft hright]
  constructor
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp
      (multiple_mem_range_of_cokernel_card α hℓ hcard hbound y)
    refine LinearMap.mem_range.mpr ⟨z, ?_⟩
    rw [LinearMap.comp_apply, hz, map_nsmul]
  · intro x hx
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range_self q' (α z)

/-- Reduction of both inclusions, using the surjective quotient map. -/
theorem reduce_image_bounds {m c : ℕ} (f : M →ₗ[R] M)
    (W : Submodule R (M ⧸ multipleLattice R M m))
    (h : (∀ x ∈ W.comap (multipleLattice R M m).mkQ, c • x ∈ LinearMap.range f) ∧
      LinearMap.range f ≤ W.comap (multipleLattice R M m).mkQ) :
    (∀ x ∈ W, c • x ∈ LinearMap.range (torsionReduction m f)) ∧
      LinearMap.range (torsionReduction m f) ≤ W := by
  constructor
  · intro x hx
    obtain ⟨y, rfl⟩ := (multipleLattice R M m).mkQ_surjective x
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (h.1 y hx)
    refine LinearMap.mem_range.mpr ⟨(multipleLattice R M m).mkQ z, ?_⟩
    rw [torsionReduction_mk, hz, map_nsmul]
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨z, rfl⟩ := (multipleLattice R M m).mkQ_surjective y
    rw [torsionReduction_mk]
    exact h.2 (LinearMap.mem_range_self f z)

/-- The image on m-torsion is between ℓ^(log_ℓ C) W and W, where m = ℓⁿ. -/
theorem reduced_image_bounds {ℓ n C a : ℕ} (q : M →ₗ[R] N) (q' : N →ₗ[R] M)
    (α : M →ₗ[R] N) (hℓ : 1 < ℓ)
    (hcancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (hleft : ∀ x, q' (q x) = (ℓ ^ n) • x) (hright : ∀ y, q (q' y) = (ℓ ^ n) • y)
    (hcard : Nat.card (N ⧸ LinearMap.range α) = ℓ ^ a) (hbound : ℓ ^ a ≤ C) :
    (∀ x ∈ LinearMap.ker (torsionReduction (ℓ ^ n) q),
      (ℓ ^ Nat.log ℓ C) • x ∈ LinearMap.range (torsionReduction (ℓ ^ n) (q'.comp α))) ∧
    LinearMap.range (torsionReduction (ℓ ^ n) (q'.comp α)) ≤
      LinearMap.ker (torsionReduction (ℓ ^ n) q) :=
  reduce_image_bounds (q'.comp α) (LinearMap.ker (torsionReduction (ℓ ^ n) q))
    (lattice_image_bounds q q' α hℓ hcancel hleft hright hcard hbound _ rfl)

/-- The large-prime case has no loss of image. -/
theorem reduced_image_eq_of_lt {ℓ n C a : ℕ} (q : M →ₗ[R] N) (q' : N →ₗ[R] M)
    (α : M →ₗ[R] N) (hℓ : 1 < ℓ)
    (hcancel : Function.Injective (fun x : M => (ℓ ^ n) • x))
    (hleft : ∀ x, q' (q x) = (ℓ ^ n) • x) (hright : ∀ y, q (q' y) = (ℓ ^ n) • y)
    (hcard : Nat.card (N ⧸ LinearMap.range α) = ℓ ^ a) (hbound : ℓ ^ a ≤ C)
    (hlarge : C < ℓ) :
    LinearMap.range (torsionReduction (ℓ ^ n) (q'.comp α)) =
      LinearMap.ker (torsionReduction (ℓ ^ n) q) := by
  have h := reduced_image_bounds q q' α hℓ hcancel hleft hright hcard hbound
  refine le_antisymm h.2 ?_
  intro x hx
  simpa only [Nat.log_of_lt hlarge, pow_zero, one_smul] using h.1 x hx

end Q473.Rank
