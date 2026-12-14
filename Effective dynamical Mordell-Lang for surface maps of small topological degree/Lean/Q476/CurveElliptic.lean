import Q476.CurveTranslation

/-!
# The linear part of a Weierstrass automorphism

For an admissible change of coordinates stabilizing an elliptic Weierstrass
equation in characteristic zero we prove that its twelfth power is one.
We use the discriminant and the first three coefficients of the equation.
The induced coordinate map on points is additive by the chord and tangent
formulas. Composing it with a translation gives the orbit decomposition
used in Section 7.
-/

namespace Q476.CurveElliptic

open WeierstrassCurve

variable {K : Type*} [Field K] {W : Affine K} {C : VariableChange K}

private theorem weight (v : Kˣ) (n : ℕ) {a b : K}
    (h : (↑v⁻¹ : K) ^ n * b = a) : (v : K) ^ n * a = b := by
  rw [← h, ← mul_assoc, ← mul_pow, v.mul_inv, one_pow, one_mul]

private theorem coeff₁ (fixed : C • W = W) :
    (C.u : K) * W.a₁ = W.a₁ + 2 * C.s := by
  have h := congrArg WeierstrassCurve.a₁ fixed
  rw [variableChange_a₁] at h
  simpa only [pow_one] using weight C.u 1 (a := W.a₁) (b := W.a₁ + 2 * C.s)
    (by simpa only [pow_one] using h)

private theorem coeff₂ (fixed : C • W = W) :
    (C.u : K) ^ 2 * W.a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
  apply weight C.u 2
  rw [← variableChange_a₂ W C, fixed]

private theorem coeff₃ (fixed : C • W = W) :
    (C.u : K) ^ 3 * W.a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
  apply weight C.u 3
  rw [← variableChange_a₃ W C, fixed]

private theorem coeff₄ (fixed : C • W = W) :
    (C.u : K) ^ 4 * W.a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
      (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
  apply weight C.u 4
  rw [← variableChange_a₄ W C, fixed]

private theorem coeff₆ (fixed : C • W = W) :
    (C.u : K) ^ 6 * W.a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
      C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
  apply weight C.u 6
  rw [← variableChange_a₆ W C, fixed]

theorem scale_twelfth [W.IsElliptic] (fixed : C • W = W) : C.u ^ 12 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply mul_right_cancel₀ W.isUnit_Δ.ne_zero
  rw [one_mul]
  apply weight C.u 12
  rw [← variableChange_Δ W C, fixed]

theorem trivial_of_scale_one [CharZero K] (fixed : C • W = W) (scale : C.u = 1) :
    C = 1 := by
  have hs := coeff₁ fixed
  have hr := coeff₂ fixed
  have ht := coeff₃ fixed
  rw [scale, Units.val_one, one_mul] at hs
  have s : C.s = 0 := by
    have h : 2 * C.s = 0 := add_left_cancel (hs.symm.trans (add_zero _).symm)
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [scale, Units.val_one, one_pow, one_mul, s, zero_mul, sub_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] at hr
  have r : C.r = 0 := by
    have h : 3 * C.r = 0 := add_left_cancel (hr.symm.trans (add_zero _).symm)
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [scale, Units.val_one, one_pow, one_mul, r, zero_mul, add_zero] at ht
  have t : C.t = 0 := by
    have h : 2 * C.t = 0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact VariableChange.ext scale r s t

theorem pow_fixed (fixed : C • W = W) (n : ℕ) : C ^ n • W = W := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, fixed, ih]

theorem variableChange_twelfth [CharZero K] [W.IsElliptic] (fixed : C • W = W) :
    C ^ 12 = 1 := by
  have scale_pow : ∀ n : ℕ, (C ^ n).u = C.u ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ C n, pow_succ C.u n]
      change (C ^ n).u * C.u = C.u ^ n * C.u
      rw [ih]
  apply trivial_of_scale_one (pow_fixed fixed 12)
  rw [scale_pow, scale_twelfth fixed]

theorem order_dvd_twelve [CharZero K] [W.IsElliptic] (fixed : C • W = W) :
    orderOf C ∣ 12 :=
  orderOf_dvd_of_pow_eq_one (variableChange_twelfth fixed)

def imageX (C : VariableChange K) (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

def imageY (C : VariableChange K) (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

theorem image_equation (fixed : C • W = W) {x y : K} (h : W.Equation x y) :
    W.Equation (imageX C x) (imageY C x y) := by
  rw [Affine.equation_iff] at h ⊢
  unfold imageX imageY
  linear_combination (C.u : K) ^ 6 * h - (C.u : K) ^ 5 * x * y * coeff₁ fixed +
    (C.u : K) ^ 4 * x ^ 2 * coeff₂ fixed - (C.u : K) ^ 3 * y * coeff₃ fixed +
    (C.u : K) ^ 2 * x * coeff₄ fixed + coeff₆ fixed

section PointAction

variable [W.IsElliptic]

theorem image_nonsingular (fixed : C • W = W) {x y : K} (h : W.Nonsingular x y) :
    W.Nonsingular (imageX C x) (imageY C x y) :=
  Affine.equation_iff_nonsingular.mp (image_equation fixed h.left)

def pointMap (fixed : C • W = W) : W.Point → W.Point
  | .zero => .zero
  | .some _ _ h => .some _ _ (image_nonsingular fixed h)

theorem pointMap_identity (fixed : C • W = W) (identity : C = 1) (P : W.Point) :
    pointMap fixed P = P := by
  subst C
  cases P <;> simp [pointMap, imageX, imageY, VariableChange.one_def]

theorem pointMap_mul {A B D : VariableChange K} (fixedA : A • W = W)
    (fixedB : B • W = W) (fixedD : D • W = W) (product : D = A * B) (P : W.Point) :
    pointMap fixedD P = pointMap fixedB (pointMap fixedA P) := by
  subst D
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointMap, Affine.Point.some.injEq, imageX, imageY,
      VariableChange.mul_def, Units.val_mul]
    constructor <;> ring

theorem pointMap_iterate (fixed : C • W = W) (P : W.Point) (n : ℕ) :
    (pointMap fixed)^[n] P = pointMap (pow_fixed fixed n) P := by
  induction n with
  | zero => exact (pointMap_identity (pow_fixed fixed 0) (pow_zero C) P).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (pointMap_mul (pow_fixed fixed n) fixed (pow_fixed fixed (n + 1))
      (pow_succ C n) P).symm

theorem pointMap_twelfth [CharZero K] (fixed : C • W = W) (P : W.Point) :
    (pointMap fixed)^[12] P = P := by
  rw [pointMap_iterate]
  exact pointMap_identity (pow_fixed fixed 12) (variableChange_twelfth fixed) P

end PointAction

private theorem image_negY (fixed : C • W = W) (x y : K) :
    imageY C x (W.negY x y) = W.negY (imageX C x) (imageY C x y) := by
  unfold imageX imageY Affine.negY
  linear_combination -((C.u : K) ^ 2 * x) * coeff₁ fixed - coeff₃ fixed

private theorem imageX_sub (C : VariableChange K) (x₁ x₂ : K) :
    imageX C x₁ - imageX C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
  unfold imageX
  ring

private theorem imageY_sub (C : VariableChange K) (x y₁ y₂ : K) :
    imageY C x y₁ - imageY C x y₂ = (C.u : K) ^ 3 * (y₁ - y₂) := by
  unfold imageY
  ring

private theorem imageX_injective (C : VariableChange K) : Function.Injective (imageX C) := by
  intro x₁ x₂ h
  have e := sub_eq_zero.mpr h
  rw [imageX_sub] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ C.u.ne_zero))

private theorem vertical_iff (fixed : C • W = W) (x₁ x₂ y₁ y₂ : K) :
    (imageX C x₁ = imageX C x₂ ∧ imageY C x₁ y₁ = W.negY (imageX C x₂) (imageY C x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
  rw [← image_negY fixed, (imageX_injective C).eq_iff]
  constructor
  · rintro ⟨rfl, hy⟩
    have e := sub_eq_zero.mpr hy
    rw [imageY_sub] at e
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ C.u.ne_zero))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem image_addX (fixed : C • W = W) (x₁ x₂ m : K) :
    imageX C (W.addX x₁ x₂ m) =
      W.addX (imageX C x₁) (imageX C x₂) ((C.u : K) * m + C.s) := by
  unfold imageX Affine.addX
  linear_combination (C.u : K) * m * coeff₁ fixed - coeff₂ fixed

private theorem image_addY (fixed : C • W = W) (x₁ x₂ y₁ m : K) :
    imageY C (W.addX x₁ x₂ m) (W.addY x₁ x₂ y₁ m) =
      W.addY (imageX C x₁) (imageX C x₂) (imageY C x₁ y₁) ((C.u : K) * m + C.s) := by
  unfold Affine.addY
  rw [image_negY fixed, image_addX fixed]
  congr 1
  unfold Affine.negAddY
  rw [← image_addX fixed]
  unfold imageX imageY
  ring

private theorem tangent_numerator (fixed : C • W = W) (x y : K) :
    3 * imageX C x ^ 2 + 2 * W.a₂ * imageX C x + W.a₄ - W.a₁ * imageY C x y =
      (C.u : K) ^ 3 * ((C.u : K) * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
        C.s * (y - W.negY x y)) := by
  unfold imageX imageY Affine.negY
  linear_combination ((C.u : K) ^ 3 * y - (C.u : K) ^ 2 * x * C.s) * coeff₁ fixed -
    2 * (C.u : K) ^ 2 * x * coeff₂ fixed - C.s * coeff₃ fixed - coeff₄ fixed

private theorem slope_ratio (u a b m s : K) (hm : m ≠ 0) (hb : b ≠ 0) :
    (m * (u * a + s * b)) / (m * b) = u * (a / b) + s := by
  field_simp

variable [DecidableEq K]

private theorem image_slope (fixed : C • W = W) {x₁ x₂ y₁ y₂ : K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (nonvertical : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    W.slope (imageX C x₁) (imageX C x₂) (imageY C x₁ y₁) (imageY C x₂ y₂) =
      (C.u : K) * W.slope x₁ x₂ y₁ y₂ + C.s := by
  by_cases hx : x₁ = x₂
  · have hy := Affine.Y_eq_of_Y_ne h₁.left h₂.left hx (fun h => nonvertical ⟨hx, h⟩)
    subst x₂
    subst y₂
    have h : y₁ ≠ W.negY x₁ y₁ := fun e => nonvertical ⟨rfl, e⟩
    have hi : imageY C x₁ y₁ ≠ W.negY (imageX C x₁) (imageY C x₁ y₁) :=
      fun e => nonvertical ((vertical_iff fixed x₁ x₁ y₁ y₁).mp ⟨rfl, e⟩)
    rw [Affine.slope_of_Y_ne rfl hi, Affine.slope_of_Y_ne rfl h,
      tangent_numerator fixed, ← image_negY fixed, imageY_sub]
    exact slope_ratio _ _ _ _ _ (pow_ne_zero _ C.u.ne_zero) (sub_ne_zero.mpr h)
  · have hi : imageX C x₁ ≠ imageX C x₂ := fun e => hx (imageX_injective C e)
    have numerator : imageY C x₁ y₁ - imageY C x₂ y₂ =
        (C.u : K) ^ 2 * ((C.u : K) * (y₁ - y₂) + C.s * (x₁ - x₂)) := by
      unfold imageY
      ring
    rw [Affine.slope_of_X_ne hi, Affine.slope_of_X_ne hx, numerator, imageX_sub]
    exact slope_ratio _ _ _ _ _ (pow_ne_zero _ C.u.ne_zero) (sub_ne_zero.mpr hx)

variable [W.IsElliptic]

theorem pointMap_add (fixed : C • W = W) (P Q : W.Point) :
    pointMap fixed (P + Q) = pointMap fixed P + pointMap fixed Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      by_cases vertical : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · have hi := (vertical_iff fixed x₁ x₂ y₁ y₂).mpr vertical
        rw [Affine.Point.add_of_Y_eq vertical.1 vertical.2]
        change (0 : W.Point) = Affine.Point.some _ _ (image_nonsingular fixed h₁) +
          Affine.Point.some _ _ (image_nonsingular fixed h₂)
        exact (Affine.Point.add_of_Y_eq hi.1 hi.2).symm
      · have hi := mt (vertical_iff fixed x₁ x₂ y₁ y₂).mp vertical
        simp only [Affine.Point.add_some vertical, pointMap, Affine.Point.add_some hi,
          Affine.Point.some.injEq]
        rw [image_slope fixed h₁ h₂ vertical]
        exact ⟨image_addX fixed _ _ _, image_addY fixed _ _ _ _⟩

def linearPart (fixed : C • W = W) : W.Point →+ W.Point where
  toFun := pointMap fixed
  map_zero' := rfl
  map_add' := pointMap_add fixed

def affineMap (fixed : C • W = W) (offset P : W.Point) : W.Point :=
  pointMap fixed P + offset

theorem affineMap_twelfth [CharZero K] (fixed : C • W = W) (offset P : W.Point) :
    (affineMap fixed offset)^[12] P = P + (affineMap fixed offset)^[12] 0 :=
  CurveTranslation.affine_twelfth (affineMap fixed offset) (linearPart fixed) offset
    (fun _ => rfl) (d := 12) dvd_rfl (pointMap_twelfth fixed) P

theorem affineMap_residue [CharZero K] (fixed : C • W = W) (offset P : W.Point) (r n : ℕ) :
    (affineMap fixed offset)^[12 * n + r] P =
      (affineMap fixed offset)^[r] P + n • (affineMap fixed offset)^[12] 0 :=
  CurveTranslation.translation_residue (affineMap fixed offset)
    ((affineMap fixed offset)^[12] 0) (affineMap_twelfth fixed offset) P r n

end Q476.CurveElliptic
