import Q474.Geometry.Quotient

/-!
# Normalizing Laurent equations by their support differences

The supports are indexed by the equations, so differences are taken only
within a single support. A point of the split torus evaluates characters by
an integral linear map into the additive notation for the group of units.
-/

namespace Q474.Geometry

open Module Additive

variable {M ι : Type*} [AddCommGroup M] (S : ι → Finset M)

/-- Only differences of weights in the same equation enter the lattice. -/
noncomputable def supportDifferenceLattice : Submodule ℤ M :=
  Submodule.span ℤ {z | ∃ i, ∃ x ∈ S i, ∃ y ∈ S i, z = x - y}

theorem supportDifference_mem {i : ι} {x y : M} (hx : x ∈ S i) (hy : y ∈ S i) :
    x - y ∈ supportDifferenceLattice S :=
  Submodule.subset_span ⟨i, x, hx, y, hy, rfl⟩

theorem supportDifferenceLattice_le_iff (N : Submodule ℤ M) :
    supportDifferenceLattice S ≤ N ↔ ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x - y ∈ N := by
  constructor
  · exact fun h _ _ hx _ hy => h (supportDifference_mem S hx hy)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, hx, y, hy, rfl⟩
    exact h i x hx y hy

theorem supportDifferenceLattice_ne_bot {i : ι} {x y : M}
    (hx : x ∈ S i) (hy : y ∈ S i) (hne : x ≠ y) :
    supportDifferenceLattice S ≠ ⊥ := by
  intro h
  have hm := supportDifference_mem S hx hy
  rw [h, Submodule.mem_bot] at hm
  exact hne (sub_eq_zero.mp hm)

theorem supportDifferenceLattice_ne_bot_of_card {i : ι} (h : 1 < (S i).card) :
    supportDifferenceLattice S ≠ ⊥ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  exact supportDifferenceLattice_ne_bot S hx hy hxy

/-- A nonmonomial equation guarantees that the quotient has a nontrivial
exponential coordinate or else has exactly the primitive time coordinate. -/
theorem supportDifference_character_branches {E κ : Type*} [AddCommGroup E]
    (T : ι → Finset (ℤ × E)) {i : ι} (h : 1 < (T i).card)
    (b : Basis κ ℤ (characterSaturation (supportDifferenceLattice T))) :
    (∃ j, (b j).val.2 ≠ 0) ∨
      (finrank ℤ (characterSaturation (supportDifferenceLattice T)) = 1 ∧
        ∀ j, (b j).val.1 = 1 ∨ (b j).val.1 = -1) := by
  by_cases hnon : ∃ j, (b j).val.2 ≠ 0
  · exact Or.inl hnon
  · right
    apply characterSaturation_pure_time _ b (supportDifferenceLattice_ne_bot_of_card T h)
    intro j
    exact not_ne_iff.mp fun hj => hnon ⟨j, hj⟩

/-- The stabilizer equations on points are constant values on each support.
The kernel here can have torsion quotient, so this uses the original lattice. -/
theorem supportDifferenceLattice_le_ker_iff {A : Type*} [AddCommGroup A]
    (χ : M →ₗ[ℤ] A) :
    supportDifferenceLattice S ≤ LinearMap.ker χ ↔
      ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, χ x = χ y := by
  simp only [supportDifferenceLattice_le_iff, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Translation of one support into the primitive lattice. -/
def normalizedWeight {i : ι} (a x : ↥(S i)) :
    characterSaturation (supportDifferenceLattice S) :=
  ⟨x.val - a.val, le_characterSaturation _ (supportDifference_mem S x.property a.property)⟩

theorem normalizedWeight_injective {i : ι} (a : ↥(S i)) :
    Function.Injective (normalizedWeight S a) := by
  intro x y h
  have he : x.val - a.val = y.val - a.val := congrArg Subtype.val h
  apply Subtype.ext
  simpa only [sub_add_cancel] using congrArg (fun z => z + a.val) he

theorem normalizedWeight_apply {A : Type*} [AddCommGroup A]
    (χ : M →ₗ[ℤ] A) {i : ι} (a x : ↥(S i)) :
    χ x.val - χ a.val =
      (χ.comp (characterSaturation (supportDifferenceLattice S)).subtype)
        (normalizedWeight S a x) :=
  (map_sub χ x.val a.val).symm

/-- Every point of the quotient torus lifts to a point upstairs.
The splitting is integral and works for all abelian target groups. -/
theorem supportRestriction_surjective [Module.Finite ℤ M] {A : Type*} [AddCommGroup A]
    (ρ : characterSaturation (supportDifferenceLattice S) →ₗ[ℤ] A) :
    ∃ χ : M →ₗ[ℤ] A, χ.comp (characterSaturation (supportDifferenceLattice S)).subtype = ρ := by
  obtain ⟨e, he, _⟩ := characterSaturation_splitting (supportDifferenceLattice S)
  refine ⟨ρ.comp ((LinearMap.fst ℤ _ _).comp e.symm.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro x
  change ρ (e.symm x.val).1 = ρ x
  rw [← he x, e.symm_apply_apply]

section Evaluation

variable {K : Type*} [Field K]

/-- A Laurent sum evaluated solely on the quotient torus. -/
noncomputable def normalizedSupportSum {i : ι} (a : ↥(S i)) (c : M → K)
    (ρ : characterSaturation (supportDifferenceLattice S) →ₗ[ℤ] Additive Kˣ) : K :=
  ∑ x : ↥(S i), c x.val * ((ρ (normalizedWeight S a x)).toMul : K)

/-- Extracting the monomial at a chosen weight leaves a polynomial in the
quotient characters. The equality holds for every point and all coefficients. -/
theorem supportSum_factor {i : ι} (a : ↥(S i)) (c : M → K)
    (χ : M →ₗ[ℤ] Additive Kˣ) :
    (∑ x : ↥(S i), c x.val * ((χ x.val).toMul : K)) =
      ((χ a.val).toMul : K) * normalizedSupportSum S a c
        (χ.comp (characterSaturation (supportDifferenceLattice S)).subtype) := by
  unfold normalizedSupportSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : χ x.val = χ a.val +
      (χ.comp (characterSaturation (supportDifferenceLattice S)).subtype)
        (normalizedWeight S a x) := by
    rw [← normalizedWeight_apply, add_comm, sub_add_cancel]
  rw [he, toMul_add, Units.val_mul, mul_left_comm]

/-- The zero locus is precisely the inverse image of the normalized zero locus. -/
theorem supportSum_eq_zero_iff {i : ι} (a : ↥(S i)) (c : M → K)
    (χ : M →ₗ[ℤ] Additive Kˣ) :
    (∑ x : ↥(S i), c x.val * ((χ x.val).toMul : K)) = 0 ↔
      normalizedSupportSum S a c
        (χ.comp (characterSaturation (supportDifferenceLattice S)).subtype) = 0 := by
  rw [supportSum_factor S a c χ, mul_eq_zero]
  exact or_iff_right (χ a.val).toMul.ne_zero

/-- Agreement only on an integral basis of the saturated lattice suffices
to test the zero locus of every equation in the family. -/
theorem supportSum_zero_iff_of_basis_agreement {κ : Type*}
    (b : Basis κ ℤ (characterSaturation (supportDifferenceLattice S)))
    (χ ψ : M →ₗ[ℤ] Additive Kˣ) (h : ∀ j, χ (b j).val = ψ (b j).val)
    {i : ι} (a : ↥(S i)) (c : M → K) :
    (∑ x : ↥(S i), c x.val * ((χ x.val).toMul : K)) = 0 ↔
      (∑ x : ↥(S i), c x.val * ((ψ x.val).toMul : K)) = 0 := by
  have hres : χ.comp (characterSaturation (supportDifferenceLattice S)).subtype =
      ψ.comp (characterSaturation (supportDifferenceLattice S)).subtype :=
    b.ext fun j => h j
  rw [supportSum_eq_zero_iff S a c χ, supportSum_eq_zero_iff S a c ψ, hres]

end Evaluation

end Q474.Geometry
