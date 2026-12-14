import Q476.CurveElliptic

/-!
# Recovering admissible coordinates from an affine ring automorphism

In the affine Weierstrass algebra the degree of the norm of a nonzero
function equals the dimension of its principal quotient over the ground
field. Thus every algebra automorphism preserves this degree. Degrees two
and three force the images of the coordinate functions to be triangular.
-/

namespace Q476.CurveEllipticRing

open Polynomial WeierstrassCurve
open WeierstrassCurve.Affine.CoordinateRing (mk)
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {W : Affine K}

theorem norm_degree_preserved (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing)
    (f : W.CoordinateRing) :
    (Algebra.norm K[X] (e f)).natDegree = (Algebra.norm K[X] f).natDegree := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have he : e f ≠ 0 := by simpa only [map_zero] using e.injective.ne hf
  rw [← finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W) he,
    ← finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W) hf]
  exact (Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {e f}) e
    (by simp [Ideal.map_span])).toLinearEquiv.finrank_eq.symm

private theorem scalar_eq (W : Affine K) (a : K) :
    mk W (C (C a)) = algebraMap K W.CoordinateRing a := by
  rw [IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
  rfl

private theorem degree_X_coordinate (W : Affine K) :
    (Algebra.norm K[X] (mk W (C X))).degree = 2 := by
  have h := Affine.CoordinateRing.degree_norm_smul_basis (W' := W) X 0
  simpa [Affine.CoordinateRing.smul, two_nsmul, one_add_one_eq_two] using h

private theorem degree_Y_coordinate (W : Affine K) :
    (Algebra.norm K[X] (mk W Y)).degree = 3 := by
  have h := Affine.CoordinateRing.degree_norm_smul_basis (W' := W) 0 1
  simpa [two_nsmul] using h

private theorem degree_two (p q : K[X])
    (h : max (2 • p.degree) (2 • q.degree + 3) = 2) :
    p.natDegree = 1 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hn
    have bound := (le_max_right _ _).trans_eq h
    rw [degree_eq_natDegree hn, two_nsmul] at bound
    norm_cast at bound
  refine ⟨?_, hq⟩
  have hp : p ≠ 0 := by
    intro hz
    simp [hz, hq] at h
  rw [degree_eq_natDegree hp, hq, degree_zero, two_nsmul, two_nsmul] at h
  rw [show (⊥ : WithBot ℕ) + ⊥ + 3 = ⊥ from rfl, max_bot_right] at h
  norm_cast at h
  omega

private theorem degree_three (p q : K[X])
    (h : max (2 • p.degree) (2 • q.degree + 3) = 3) :
    p.natDegree ≤ 1 ∧ q.natDegree = 0 ∧ q ≠ 0 := by
  have hq : q ≠ 0 := by
    intro hz
    by_cases hp : p = 0
    · simp [hp, hz] at h
    rw [degree_eq_natDegree hp, hz, degree_zero, two_nsmul, two_nsmul] at h
    rw [show (⊥ : WithBot ℕ) + ⊥ + 3 = ⊥ from rfl, max_bot_right] at h
    norm_cast at h
    omega
  refine ⟨?_, ?_, hq⟩
  · by_cases hz : p = 0
    · simp [hz]
    have bound := (le_max_left _ _).trans_eq h
    rw [degree_eq_natDegree hz, two_nsmul] at bound
    norm_cast at bound
    omega
  · have bound := (le_max_right _ _).trans_eq h
    rw [degree_eq_natDegree hq, two_nsmul] at bound
    norm_cast at bound
    omega

theorem image_X (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) :
    ∃ a r : K, a ≠ 0 ∧ e (mk W (C X)) =
      algebraMap K W.CoordinateRing a * mk W (C X) + algebraMap K W.CoordinateRing r := by
  have h := norm_degree_preserved e (mk W (C X))
  have hd : (Algebra.norm K[X] (e (mk W (C X)))).degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mpr
      (h.trans ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mp
        (degree_X_coordinate W)))
  obtain ⟨p, q, repr⟩ := Affine.CoordinateRing.exists_smul_basis_eq (e (mk W (C X)))
  rw [← repr, Affine.CoordinateRing.degree_norm_smul_basis] at hd
  obtain ⟨hp, hq⟩ := degree_two p q hd
  obtain ⟨a, ha, r, hr⟩ := natDegree_eq_one.mp hp
  refine ⟨a, r, ha, ?_⟩
  rw [← repr, ← hr, hq, zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]
  simp only [map_add, map_mul, scalar_eq]

theorem image_Y (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) :
    ∃ b c t : K, b ≠ 0 ∧ e (mk W Y) = algebraMap K W.CoordinateRing b * mk W Y +
      algebraMap K W.CoordinateRing c * mk W (C X) + algebraMap K W.CoordinateRing t := by
  have h := norm_degree_preserved e (mk W Y)
  have hd : (Algebra.norm K[X] (e (mk W Y))).degree = 3 :=
    (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mpr
      (h.trans ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mp
        (degree_Y_coordinate W)))
  obtain ⟨p, q, repr⟩ := Affine.CoordinateRing.exists_smul_basis_eq (e (mk W Y))
  rw [← repr, Affine.CoordinateRing.degree_norm_smul_basis] at hd
  obtain ⟨hp, hq, hn⟩ := degree_three p q hd
  obtain ⟨c, t, ht⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
  obtain ⟨b, hb⟩ := natDegree_eq_zero.mp hq
  have ne : b ≠ 0 := by
    intro hz
    rw [← hb, hz, map_zero] at hn
    exact hn rfl
  refine ⟨b, c, t, ne, ?_⟩
  rw [← repr, ht, ← hb]
  simp only [Affine.CoordinateRing.smul, map_add, map_mul, scalar_eq, mul_one]
  ac_rfl

theorem coordinate_equation (W : Affine K) :
    mk W Y ^ 2 + algebraMap K W.CoordinateRing W.a₁ * mk W (C X) * mk W Y +
        algebraMap K W.CoordinateRing W.a₃ * mk W Y =
      mk W (C X) ^ 3 + algebraMap K W.CoordinateRing W.a₂ * mk W (C X) ^ 2 +
        algebraMap K W.CoordinateRing W.a₄ * mk W (C X) + algebraMap K W.CoordinateRing W.a₆ := by
  have h := Affine.CoordinateRing.smul_basis_mul_Y (W' := W) 0 1
  simp only [zero_smul, one_smul, zero_add, one_mul, zero_sub] at h
  simp only [Affine.CoordinateRing.smul, map_add, map_mul, map_pow, map_neg, scalar_eq,
    mul_one] at h
  linear_combination h

private theorem basis_coefficients (W : Affine K) (a b c d e f : K)
    (h : algebraMap K W.CoordinateRing a * mk W (C X) ^ 3 +
      algebraMap K W.CoordinateRing b * mk W (C X) ^ 2 +
      algebraMap K W.CoordinateRing c * mk W (C X) + algebraMap K W.CoordinateRing d +
      (algebraMap K W.CoordinateRing e * mk W (C X) + algebraMap K W.CoordinateRing f) *
        mk W Y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have rel : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) • (1 : W.CoordinateRing) +
      (C e * X + C f) • mk W Y = 0 := by
    simp only [Affine.CoordinateRing.smul, map_add, map_mul, map_pow, scalar_eq, mul_one]
    exact h
  obtain ⟨p, q⟩ := Affine.CoordinateRing.smul_basis_eq_zero rel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X] using congrArg (fun z => z.coeff 3) p
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X] using congrArg (fun z => z.coeff 2) p
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X] using congrArg (fun z => z.coeff 1) p
  · simpa [coeff_C_mul_X_pow, coeff_C_mul_X] using congrArg (fun z => z.coeff 0) p
  · simpa [coeff_C_mul_X] using congrArg (fun z => z.coeff 1) q
  · simpa [coeff_C_mul_X] using congrArg (fun z => z.coeff 0) q

private theorem transformed_coefficients (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing)
    {a b c r t : K}
    (hx : e (mk W (C X)) =
      algebraMap K W.CoordinateRing a * mk W (C X) + algebraMap K W.CoordinateRing r)
    (hy : e (mk W Y) = algebraMap K W.CoordinateRing b * mk W Y +
      algebraMap K W.CoordinateRing c * mk W (C X) + algebraMap K W.CoordinateRing t) :
    b ^ 2 - a ^ 3 = 0 ∧
    c ^ 2 + W.a₁ * a * c - 3 * a ^ 2 * r - W.a₂ * a ^ 2 + b ^ 2 * W.a₂ = 0 ∧
    2 * c * t + W.a₁ * (a * t + r * c) + W.a₃ * c - 3 * a * r ^ 2 -
      2 * W.a₂ * a * r - W.a₄ * a + b ^ 2 * W.a₄ = 0 ∧
    t ^ 2 + W.a₁ * r * t + W.a₃ * t - r ^ 3 - W.a₂ * r ^ 2 - W.a₄ * r -
      W.a₆ + b ^ 2 * W.a₆ = 0 ∧
    2 * b * c + W.a₁ * a * b - b ^ 2 * W.a₁ = 0 ∧
    2 * b * t + W.a₁ * r * b + W.a₃ * b - b ^ 2 * W.a₃ = 0 := by
  have image := congrArg e (coordinate_equation W)
  simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, hx, hy] at image
  apply basis_coefficients W
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination image - (algebraMap K W.CoordinateRing b) ^ 2 * coordinate_equation W

private theorem unweight (u : Kˣ) (n : ℕ) {a b : K}
    (h : (u : K) ^ n * a = b) : (↑u⁻¹ : K) ^ n * b = a := by
  rw [← h, ← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]

private theorem change_fixed (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing)
    (D : VariableChange K)
    (hx : e (mk W (C X)) =
      algebraMap K W.CoordinateRing ((D.u : K) ^ 2) * mk W (C X) +
        algebraMap K W.CoordinateRing D.r)
    (hy : e (mk W Y) = algebraMap K W.CoordinateRing ((D.u : K) ^ 3) * mk W Y +
      algebraMap K W.CoordinateRing ((D.u : K) ^ 2 * D.s) * mk W (C X) +
        algebraMap K W.CoordinateRing D.t) : D • W = W := by
  obtain ⟨_, h₂, h₄, h₆, h₁, h₃⟩ := transformed_coefficients e hx hy
  apply WeierstrassCurve.ext
  · rw [variableChange_a₁]
    have h : (D.u : K) * W.a₁ = W.a₁ + 2 * D.s := by
      apply mul_left_cancel₀ (pow_ne_zero 5 D.u.ne_zero)
      linear_combination -h₁
    rw [← h, ← mul_assoc, D.u.inv_mul, one_mul]
  · rw [variableChange_a₂]
    apply unweight D.u 2
    apply mul_left_cancel₀ (pow_ne_zero 4 D.u.ne_zero)
    linear_combination h₂
  · rw [variableChange_a₃]
    apply unweight D.u 3
    apply mul_left_cancel₀ (pow_ne_zero 3 D.u.ne_zero)
    linear_combination -h₃
  · rw [variableChange_a₄]
    apply unweight D.u 4
    apply mul_left_cancel₀ (pow_ne_zero 2 D.u.ne_zero)
    linear_combination h₄
  · rw [variableChange_a₆]
    apply unweight D.u 6
    linear_combination h₆

/-- A ground-field algebra automorphism of the affine Weierstrass coordinate ring
determines an admissible change stabilizing the given equation. -/
theorem exists_variableChange (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) :
    ∃ D : VariableChange K, D • W = W ∧
      e (mk W (C X)) = algebraMap K W.CoordinateRing ((D.u : K) ^ 2) * mk W (C X) +
        algebraMap K W.CoordinateRing D.r ∧
      e (mk W Y) = algebraMap K W.CoordinateRing ((D.u : K) ^ 3) * mk W Y +
        algebraMap K W.CoordinateRing ((D.u : K) ^ 2 * D.s) * mk W (C X) +
        algebraMap K W.CoordinateRing D.t := by
  obtain ⟨a, r, ha, hx⟩ := image_X e
  obtain ⟨b, c, t, hb, hy⟩ := image_Y e
  have relation := sub_eq_zero.mp (transformed_coefficients e hx hy).1
  let u := Units.mk0 (b / a) (div_ne_zero hb ha)
  have square : (u : K) ^ 2 = a := by
    change (b / a) ^ 2 = a
    rw [div_pow, relation]
    apply (div_eq_iff (pow_ne_zero 2 ha)).mpr
    ring
  have cube : (u : K) ^ 3 = b := by
    rw [pow_succ, square]
    change a * (b / a) = b
    field_simp
  have shear : (u : K) ^ 2 * (c / a) = c := by
    rw [square]
    field_simp
  rw [← square] at hx
  rw [← cube, ← shear] at hy
  exact ⟨⟨u, r, c / a, t⟩, change_fixed e ⟨u, r, c / a, t⟩ hx hy, hx, hy⟩

/-- Evaluation at an affine point descends to the coordinate ring. -/
theorem exists_evaluation {x y : K} (h : W.Equation x y) :
    ∃ q : W.CoordinateRing →ₐ[K] K, q (mk W (C X)) = x ∧ q (mk W Y) = y := by
  have root : W.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rw [eval₂_evalRingHom]
    exact h
  let q : W.CoordinateRing →+* K := AdjoinRoot.lift (evalRingHom x) y root
  have eval (p : K[X][Y]) : q (mk W p) = p.eval₂ (evalRingHom x) y :=
    AdjoinRoot.lift_mk root p
  have scalars : ∀ a, q (algebraMap K W.CoordinateRing a) = algebraMap K K a := by
    intro a
    rw [← scalar_eq, eval, eval₂_C]
    simp
  refine ⟨{ q with commutes' := scalars }, ?_, ?_⟩
  · change q (mk W (C X)) = x
    rw [eval, eval₂_C]
    simp
  · change q (mk W Y) = y
    rw [eval, eval₂_X]

/-- The pullback rule on finite points, together with preservation of the origin. -/
def InducedBy (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) (F : W.Point → W.Point) : Prop :=
  F 0 = 0 ∧ ∀ (x y : K) (h : W.Nonsingular x y) (q : W.CoordinateRing →ₐ[K] K),
    q (mk W (C X)) = x → q (mk W Y) = y →
    ∃ h' : W.Nonsingular (q (e (mk W (C X)))) (q (e (mk W Y))),
      F (.some x y h) = .some _ _ h'

variable [W.IsElliptic]

theorem point_action (e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing) :
    ∃ (D : VariableChange K) (fixed : D • W = W),
      ∀ F : W.Point → W.Point, InducedBy e F ↔ F = CurveElliptic.pointMap fixed := by
  obtain ⟨D, fixed, hx, hy⟩ := exists_variableChange e
  have coordinates (x y : K) (q : W.CoordinateRing →ₐ[K] K)
      (qx : q (mk W (C X)) = x) (qy : q (mk W Y) = y) :
      q (e (mk W (C X))) = CurveElliptic.imageX D x ∧
      q (e (mk W Y)) = CurveElliptic.imageY D x y := by
    rw [hx, hy]
    simp only [map_add, map_mul, AlgHom.commutes, qx, qy]
    simp [CurveElliptic.imageX, CurveElliptic.imageY]
  refine ⟨D, fixed, ?_⟩
  intro F
  constructor
  · rintro ⟨zero, finite⟩
    funext P
    cases P with
    | zero => exact zero
    | some x y h =>
      obtain ⟨q, qx, qy⟩ := exists_evaluation h.left
      obtain ⟨ex, ey⟩ := coordinates x y q qx qy
      have value := finite x y h q qx qy
      rw [ex, ey] at value
      exact value.choose_spec
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro x y h q qx qy
    obtain ⟨ex, ey⟩ := coordinates x y q qx qy
    rw [ex, ey]
    exact ⟨CurveElliptic.image_nonsingular fixed h, rfl⟩

variable [CharZero K] {e : W.CoordinateRing ≃ₐ[K] W.CoordinateRing} {F : W.Point → W.Point}

theorem twelfth (pullback : InducedBy e F) (P : W.Point) : F^[12] P = P := by
  obtain ⟨D, fixed, action⟩ := point_action e
  rw [(action F).mp pullback]
  exact CurveElliptic.pointMap_twelfth fixed P

variable [DecidableEq K]

theorem translated_twelfth (u : W.Point → W.Point) (offset : W.Point)
    (pullback : InducedBy e F) (decomposition : ∀ P, u P = F P + offset) (P : W.Point) :
    u^[12] P = P + u^[12] 0 := by
  obtain ⟨D, fixed, action⟩ := point_action e
  have eq : u = CurveElliptic.affineMap fixed offset := by
    funext Q
    rw [decomposition, (action F).mp pullback]
    rfl
  rw [eq]
  exact CurveElliptic.affineMap_twelfth fixed offset P

theorem translated_residue (u : W.Point → W.Point) (offset : W.Point)
    (pullback : InducedBy e F) (decomposition : ∀ P, u P = F P + offset)
    (P : W.Point) (r n : ℕ) :
    u^[12 * n + r] P = u^[r] P + n • u^[12] 0 :=
  CurveTranslation.translation_residue u (u^[12] 0)
    (translated_twelfth u offset pullback decomposition) P r n

theorem residue_of_normalized_pullback (u : W.Point → W.Point)
    (pullback : InducedBy e (fun Q => u Q - u 0)) (P : W.Point) (r n : ℕ) :
    u^[12 * n + r] P = u^[r] P + n • u^[12] 0 :=
  translated_residue u (u 0) pullback (fun Q => (sub_add_cancel (u Q) (u 0)).symm) P r n

end Q476.CurveEllipticRing
