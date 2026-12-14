import Mathlib.FieldTheory.Differential.Basic

/-!
Extension of derivations in a tower K ⊆ L ⊆ F. Mathlib's primitive
element construction extends the underlying integer-linear derivation.
The tower identity makes the extension vanish on K, hence K-linear.
-/

namespace Q474.Geometry

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (F : Type*) [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]

/-- An extension as an absolute derivation is automatically relative to
the original constant field. This step uses no finiteness assumption. -/
theorem exists_extension_derivation_of_int (d : Derivation K L L)
    (D : Derivation ℤ F F)
    (extendsBase : ∀ x, D (algebraMap L F x) = algebraMap L F (d x)) :
    ∃ E : Derivation K F F, ∀ y, E y = D y := by
  have constants (a : K) : D (algebraMap K F a) = 0 := by
    rw [IsScalarTower.algebraMap_apply K L F a, extendsBase, d.map_algebraMap, map_zero]
  let f : F →ₗ[K] F :=
    { toFun := D
      map_add' := fun x y => map_add D x y
      map_smul' := by
        intro a y
        change D (a • y) = a • D y
        rw [Algebra.smul_def, D.leibniz, constants, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def] }
  exact ⟨Derivation.mk' f (fun x y => D.leibniz x y), fun _ => rfl⟩

variable [CharZero L] [FiniteDimensional L F]

/-- Every derivation on L over K extends to a finite extension of L in
characteristic zero. -/
theorem exists_extension_derivation (d : Derivation K L L) :
    ∃ D : Derivation K F F, ∀ x, D (algebraMap L F x) = algebraMap L F (d x) := by
  let _ : Differential L := ⟨d.restrictScalars ℤ⟩
  let _ : Differential F := Differential.differentialFiniteDimensional L F
  let _ : DifferentialAlgebra L F := Differential.differentialAlgebraFiniteDimensional
  have h (x : L) : Differential.deriv (algebraMap L F x) = algebraMap L F (d x) :=
    deriv_algebraMap x
  obtain ⟨D, hD⟩ := exists_extension_derivation_of_int F d Differential.deriv h
  exact ⟨D, fun x => (hD _).trans (h x)⟩

omit [IsScalarTower K L F] in
/-- Two extensions agreeing on L agree everywhere. -/
theorem extension_derivation_unique (d : Derivation K L L) (D E : Derivation K F F)
    (hD : ∀ x, D (algebraMap L F x) = algebraMap L F (d x))
    (hE : ∀ x, E (algebraMap L F x) = algebraMap L F (d x)) :
    D = E := by
  let _ : Differential L := ⟨d.restrictScalars ℤ⟩
  let _ : Unique {_a : Differential F // DifferentialAlgebra L F} :=
    Differential.uniqueDifferentialAlgebraFiniteDimensional
  let asExtension (A : Derivation K F F)
      (h : ∀ x, A (algebraMap L F x) = algebraMap L F (d x)) :
      {_a : Differential F // DifferentialAlgebra L F} := by
    let inst : Differential F := ⟨A.restrictScalars ℤ⟩
    have hinst : DifferentialAlgebra L F := ⟨h⟩
    exact ⟨inst, hinst⟩
  have heq : D.restrictScalars ℤ = E.restrictScalars ℤ :=
    congrArg (fun a : {_a : Differential F // DifferentialAlgebra L F} => a.val.deriv)
      (Subsingleton.elim (asExtension D hD) (asExtension E hE))
  exact Derivation.ext fun x => Derivation.congr_fun heq x

end Q474.Geometry
