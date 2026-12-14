import Mathlib

/-!
# Q476, §4. Denominators for a module of sections

Let A be the coordinate ring over the affine chart of the projection, t the
pullback of its coordinate, M the module of sections of the second hyperplane
bundle, and a a section generating it on the fiber above c. On the quotient
M/Aa the characteristic polynomial of t clears all denominators. This works
for a nontrivial line bundle. The geometric degree input is an upper bound
for the length of the affine zero scheme of a, measured over the ground field.
-/

open Polynomial

namespace Q476.GeomCurveDenominator

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- On a finite-dimensional A-module, surjectivity of c - t implies that the
characteristic polynomial is nonzero at c. It annihilates the whole module. -/
theorem annihilating_polynomial (Q : Type*) [AddCommGroup Q] [Module k Q]
    [Module A Q] [IsScalarTower k A Q] [SMulCommClass A k Q] [FiniteDimensional k Q]
    (t : A) (c : k)
    (surj : Function.Surjective (fun x : Q => (algebraMap k A c - t) • x)) :
    ∃ P : k[X], P.Monic ∧ P.natDegree = Module.finrank k Q ∧
      P.eval c ≠ 0 ∧ ∀ x : Q, aeval t P • x = 0 := by
  let T : Module.End k Q := Algebra.lsmul k k Q t
  have onto : Function.Surjective (algebraMap k (Module.End k Q) c - T) := by
    intro y
    obtain ⟨x, hx⟩ := surj y
    refine ⟨x, ?_⟩
    change (algebraMap k A c - t) • x = y at hx
    rw [sub_smul, algebraMap_smul] at hx
    exact hx
  refine ⟨T.charpoly, T.charpoly_monic, T.charpoly_natDegree, ?_, ?_⟩
  · rw [LinearMap.eval_charpoly]
    exact (LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.mpr onto,
      onto⟩).isUnit_det'.ne_zero
  · intro x
    have kill : Algebra.lsmul k k Q (aeval t T.charpoly) = 0 := by
      rw [← aeval_algHom_apply]
      exact T.aeval_self_charpoly
    exact congrArg (fun f : Module.End k Q => f x) kill

section Sections

variable {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [SMulCommClass A k M]

/-- The displayed representation of each section is precisely generation by
a modulo the equation of the chosen fiber. No basis of M over A is used. -/
theorem denominator_polynomial (t : A) (c : k) (a : M)
    [FiniteDimensional k (M ⧸ Submodule.span A ({a} : Set M))]
    (fiber : ∀ y : M, ∃ (z : M) (b : A), (algebraMap k A c - t) • z + b • a = y) :
    ∃ P : k[X], P.Monic ∧
      P.natDegree = Module.finrank k (M ⧸ Submodule.span A ({a} : Set M)) ∧
      P.eval c ≠ 0 ∧ ∀ y : M, ∃ v : A, v • a = aeval t P • y := by
  let N := Submodule.span A ({a} : Set M)
  have ha : N.mkQ a = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self a
  have onto : Function.Surjective (fun x : M ⧸ N => (algebraMap k A c - t) • x) := by
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    obtain ⟨z, b, hy⟩ := fiber y
    refine ⟨N.mkQ z, ?_⟩
    rw [← hy, map_add, map_smul, map_smul, ha, smul_zero, add_zero]
  obtain ⟨P, monic, degree, nonzero, kill⟩ :=
    annihilating_polynomial (M ⧸ N) t c onto
  refine ⟨P, monic, degree, nonzero, fun y => ?_⟩
  apply Submodule.mem_span_singleton.mp
  change aeval t P • y ∈ N
  rw [← Submodule.Quotient.mk_eq_zero N]
  change N.mkQ (aeval t P • y) = 0
  rw [map_smul]
  exact kill _

/-- The common denominator can be taken to be a binary form of the specified
degree. Padding by powers of the second variable preserves the affine value. -/
theorem homogeneous_denominator (t : A) (c : k) (a : M) (E : ℕ)
    [FiniteDimensional k (M ⧸ Submodule.span A ({a} : Set M))]
    (lengthBound : Module.finrank k (M ⧸ Submodule.span A ({a} : Set M)) ≤ E)
    (fiber : ∀ y : M, ∃ (z : M) (b : A), (algebraMap k A c - t) • z + b • a = y) :
    ∃ R : MvPolynomial (Fin 2) k, R.IsHomogeneous E ∧
      MvPolynomial.eval ![c, 1] R ≠ 0 ∧
      ∀ y : M, ∃ v : A, v • a = MvPolynomial.aeval ![t, 1] R • y := by
  obtain ⟨P, _, degree, nonzero, clear⟩ := denominator_polynomial t c a fiber
  have bound : P.natDegree ≤ E := degree.le.trans lengthBound
  refine ⟨P.homogenize E, P.isHomogeneous_homogenize, ?_, ?_⟩
  · rw [Polynomial.eval_homogenize bound _ (by simp)]
    simpa using nonzero
  · rw [Polynomial.aeval_homogenize_of_eq_one bound _ (by simp)]
    exact clear

end Sections

/-- A trivialization over the function field turns the module relation into
regular representatives for every power of the ratio. -/
theorem regular_powers {M F : Type*} [AddCommGroup M] [Module A M] [Field F]
    [Algebra A F] (φ : M →ₗ[A] F) {a y : M} {v r : A}
    (ha : φ a ≠ 0) (cleared : v • a = r • y) (q : ℕ) :
    algebraMap A F (v ^ q) = algebraMap A F r ^ q * (φ y / φ a) ^ q := by
  have h := congrArg φ cleared
  rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def] at h
  have single : algebraMap A F v = algebraMap A F r * (φ y / φ a) := by
    rw [← mul_div_assoc, eq_div_iff ha]
    exact h
  rw [map_pow, single, mul_pow]

end Q476.GeomCurveDenominator
