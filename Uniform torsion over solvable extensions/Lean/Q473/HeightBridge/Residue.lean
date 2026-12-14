import Q473.Height.Regular

/-!
# Evaluation by residue maps

At a pole we assign zero. All the ring identities below are proved on
the indicated subrings of the function field. The arguments use neither
maximality of the kernels nor a choice of representatives of residues.
-/

namespace Q473.Height

variable {P F k X : Type*} [Field F] [Field k]
    (R : P → Subring F) (φ : ∀ p, R p →+* k)

/-- Extend the residue maps to total functions on the function field. -/
noncomputable def residueEval (x : F) (p : P) : k := by
  classical
  exact if hx : x ∈ R p then φ p ⟨x, hx⟩ else 0

theorem residueEval_of_mem {x : F} {p : P} (hx : x ∈ R p) :
    residueEval R φ x p = φ p ⟨x, hx⟩ := by
  rw [residueEval, dif_pos hx]

theorem residueEval_of_notMem {x : F} {p : P} (hx : x ∉ R p) :
    residueEval R φ x p = 0 := by
  rw [residueEval, dif_neg hx]

theorem residueEval_zero (p : P) : residueEval R φ 0 p = 0 := by
  rw [residueEval_of_mem R φ (R p).zero_mem]
  exact map_zero (φ p)

theorem residueEval_one (p : P) : residueEval R φ 1 p = 1 := by
  rw [residueEval_of_mem R φ (R p).one_mem]
  exact map_one (φ p)

theorem residueEval_add {x y : F} {p : P} (hx : x ∈ R p) (hy : y ∈ R p) :
    residueEval R φ (x + y) p = residueEval R φ x p + residueEval R φ y p := by
  rw [residueEval_of_mem R φ ((R p).add_mem hx hy),
    residueEval_of_mem R φ hx, residueEval_of_mem R φ hy]
  exact map_add (φ p) (⟨x, hx⟩ : R p) (⟨y, hy⟩ : R p)

theorem residueEval_mul {x y : F} {p : P} (hx : x ∈ R p) (hy : y ∈ R p) :
    residueEval R φ (x * y) p = residueEval R φ x p * residueEval R φ y p := by
  rw [residueEval_of_mem R φ ((R p).mul_mem hx hy),
    residueEval_of_mem R φ hx, residueEval_of_mem R φ hy]
  exact map_mul (φ p) (⟨x, hx⟩ : R p) (⟨y, hy⟩ : R p)

theorem residueEval_pow {x : F} {p : P} (hx : x ∈ R p) (n : ℕ) :
    residueEval R φ (x ^ n) p = residueEval R φ x p ^ n := by
  rw [residueEval_of_mem R φ ((R p).pow_mem hx n), residueEval_of_mem R φ hx]
  exact map_pow (φ p) (⟨x, hx⟩ : R p) n

/-- A prescribed good locus may be smaller than the full regular locus. -/
theorem residueEval_regular (point : P → X) (bad : F → Set X)
    (hmem : ∀ x p, point p ∉ bad x → x ∈ R p) :
    RegularEval (fun x p => point p ∉ bad x) (residueEval R φ) where
  zero p _ := residueEval_zero R φ p
  one p _ := residueEval_one R φ p
  add x y p hx hy _ := residueEval_add R φ (hmem x p hx) (hmem y p hy)
  mul x y p hx hy _ := residueEval_mul R φ (hmem x p hx) (hmem y p hy)

theorem residueEval_mul_inv {x : F} {p : P} (hx : x ≠ 0)
    (hmem : x ∈ R p) (hinv : x⁻¹ ∈ R p) :
    residueEval R φ x p * residueEval R φ x⁻¹ p = 1 := by
  rw [← residueEval_mul R φ hmem hinv, mul_inv_cancel₀ hx, residueEval_one]

/-- A function invertible in the local ring has nonzero residue. -/
theorem residueEval_ne_zero {x : F} {p : P} (hx : x ≠ 0)
    (hmem : x ∈ R p) (hinv : x⁻¹ ∈ R p) : residueEval R φ x p ≠ 0 := by
  intro hz
  have h := residueEval_mul_inv R φ hx hmem hinv
  rw [hz, zero_mul] at h
  exact zero_ne_one h

theorem residueEval_inv {x : F} {p : P} (hx : x ≠ 0)
    (hmem : x ∈ R p) (hinv : x⁻¹ ∈ R p) :
    residueEval R φ x⁻¹ p = (residueEval R φ x p)⁻¹ := by
  have hne := residueEval_ne_zero R φ hx hmem hinv
  apply mul_left_cancel₀ hne
  rw [residueEval_mul_inv R φ hx hmem hinv, mul_inv_cancel₀ hne]

/-- Evaluate the regular ratios used in pluricanonical coordinates. -/
theorem residueEval_div_pow {x y : F} {p : P}
    (hx : x ∈ R p) (hy : y ∈ R p) (hne : y ≠ 0) (hinv : y⁻¹ ∈ R p) (n : ℕ) :
    residueEval R φ (x / y ^ n) p = residueEval R φ x p / residueEval R φ y p ^ n := by
  rw [div_eq_mul_inv, ← inv_pow, residueEval_mul R φ hx ((R p).pow_mem hinv n),
    residueEval_pow R φ hinv, residueEval_inv R φ hne hy hinv, inv_pow, div_eq_mul_inv]

end Q473.Height
