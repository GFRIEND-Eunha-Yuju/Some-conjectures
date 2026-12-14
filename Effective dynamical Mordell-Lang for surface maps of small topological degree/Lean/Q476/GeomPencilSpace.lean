import Mathlib

/-! Homogeneous pieces of the coordinate ring and their images in its
fraction field. No choice of representatives in the quotient is needed. -/

namespace Q476.GeomPencilSpace

open MvPolynomial

variable {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))

noncomputable def piece (n : ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
  (homogeneousSubmodule σ K n).map (Ideal.Quotient.mkₐ K I).toLinearMap

instance instFinitePiece [Finite σ] (n : ℕ) : FiniteDimensional K (piece I n) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg σ K n).map
    (Ideal.Quotient.mkₐ K I).toLinearMap)

variable [I.IsPrime]

noncomputable def image (L : MvPolynomial σ K) :
    FractionRing (MvPolynomial σ K ⧸ I) :=
  algebraMap (MvPolynomial σ K ⧸ I) (FractionRing (MvPolynomial σ K ⧸ I))
    (Ideal.Quotient.mk I L)

noncomputable def fieldPiece (n : ℕ) :
    Submodule K (FractionRing (MvPolynomial σ K ⧸ I)) :=
  (piece I n).map (IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ I)
    (FractionRing (MvPolynomial σ K ⧸ I))).toLinearMap

instance instFiniteFieldPiece [Finite σ] (n : ℕ) : FiniteDimensional K (fieldPiece I n) := by
  apply Module.Finite.of_fg
  unfold fieldPiece
  exact (Module.Finite.iff_fg.mp (instFinitePiece I n)).map _

theorem fieldPiece_finrank (n : ℕ) :
    Module.finrank K (fieldPiece I n) = Module.finrank K (piece I n) := by
  let f := (IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ I)
    (FractionRing (MvPolynomial σ K ⧸ I))).toLinearMap
  have hinj : Function.Injective f :=
    IsFractionRing.injective (MvPolynomial σ K ⧸ I) (FractionRing (MvPolynomial σ K ⧸ I))
  exact (Submodule.equivMapOfInjective f hinj (piece I n)).finrank_eq.symm

theorem image_mem (L : MvPolynomial σ K) {n : ℕ} (hL : L.IsHomogeneous n) :
    image I L ∈ fieldPiece I n := by
  refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I L, ?_, rfl⟩
  exact Submodule.mem_map.mpr ⟨L, hL, rfl⟩

private theorem homogeneous_pow (L : MvPolynomial σ K) (hL : L.IsHomogeneous 1)
    (n : ℕ) : (L ^ n).IsHomogeneous n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isHomogeneous_one σ K
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hL

/-- The membership premise for the Hilbert slope bound. -/
theorem mem (L₀ L₁ L₂ : MvPolynomial σ K)
    (h₀ : L₀.IsHomogeneous 1) (h₁ : L₁.IsHomogeneous 1) (h₂ : L₂.IsHomogeneous 1)
    (i j k : ℕ) :
    image I L₀ ^ i * image I L₁ ^ j * image I L₂ ^ k ∈ fieldPiece I (i + j + k) := by
  have hm := ((homogeneous_pow L₀ h₀ i).mul (homogeneous_pow L₁ h₁ j)).mul
    (homogeneous_pow L₂ h₂ k)
  simpa only [image, map_mul, map_pow] using image_mem I _ hm

end Q476.GeomPencilSpace
