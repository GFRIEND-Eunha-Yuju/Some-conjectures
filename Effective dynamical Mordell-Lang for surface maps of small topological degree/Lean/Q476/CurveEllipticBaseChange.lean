import Mathlib

/-! The point map applies a field embedding coordinatewise. -/

namespace Q476.CurveEllipticBaseChange

open WeierstrassCurve

variable {E K : Type*} [Field E] [Field K]
variable {W₀ : WeierstrassCurve E} {W : WeierstrassCurve K}

theorem nonsingular (f : E →+* K) (eq : W₀.map f = W) {x y : E}
    (h : W₀.toAffine.Nonsingular x y) : W.toAffine.Nonsingular (f x) (f y) := by
  subst W
  exact (W₀.toAffine.map_nonsingular f.injective x y).mpr h

def point (f : E →+* K) (eq : W₀.map f = W) : W₀.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (f x) (f y) (nonsingular f eq h)

variable [DecidableEq E] [DecidableEq K]

private theorem point_add (f : E →+* K) (eq : W₀.map f = W) (P Q : W₀.toAffine.Point) :
    point f eq (P + Q) = point f eq P + point f eq Q := by
  subst W
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have vertical :
          (f x₁ = f x₂ ∧ f y₁ = (W₀.map f).toAffine.negY (f x₂) (f y₂)) ↔
          (x₁ = x₂ ∧ y₁ = W₀.toAffine.negY x₂ y₂) := by
        rw [Affine.map_negY, f.injective.eq_iff, f.injective.eq_iff]
      by_cases h : x₁ = x₂ ∧ y₁ = W₀.toAffine.negY x₂ y₂
      · have hi := vertical.mpr h
        rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change (0 : (W₀.map f).toAffine.Point) =
          Affine.Point.some _ _ (nonsingular f rfl h₁) +
          Affine.Point.some _ _ (nonsingular f rfl h₂)
        exact (Affine.Point.add_of_Y_eq hi.1 hi.2).symm
      · have hi := mt vertical.mp h
        simp only [Affine.Point.add_some h, point, Affine.Point.add_some hi,
          Affine.Point.some.injEq]
        rw [Affine.map_slope, Affine.map_addX, Affine.map_addY]
        exact ⟨rfl, rfl⟩

def map (f : E →+* K) (eq : W₀.map f = W) : W₀.toAffine.Point →+ W.toAffine.Point where
  toFun := point f eq
  map_zero' := rfl
  map_add' := point_add f eq

theorem map_some (f : E →+* K) (eq : W₀.map f = W) {x y : E}
    (h : W₀.toAffine.Nonsingular x y) :
    map f eq (.some x y h) = .some (f x) (f y) (nonsingular f eq h) := rfl

theorem map_some_eq (f : E →+* K) (eq : W₀.map f = W) {x y : E} {x' y' : K}
    (h : W₀.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y')
    (hx : f x = x') (hy : f y = y') :
    map f eq (.some x y h) = .some x' y' h' := by
  subst x'
  subst y'
  rfl

theorem map_injective (f : E →+* K) (eq : W₀.map f = W) : Function.Injective (map f eq) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hy =>
      exact ((Affine.Point.some_ne_zero (nonsingular f eq hy)) h.symm).elim
  | some x y hx =>
    cases Q with
    | zero => exact ((Affine.Point.some_ne_zero (nonsingular f eq hx)) h).elim
    | some x' y' hy =>
      rw [map_some, map_some, Affine.Point.some.injEq] at h
      rw [Affine.Point.some.injEq]
      exact ⟨f.injective h.1, f.injective h.2⟩

theorem map_iterate (f : E →+* K) (eq : W₀.map f = W)
    (u₀ : W₀.toAffine.Point → W₀.toAffine.Point) (u : W.toAffine.Point → W.toAffine.Point)
    (commutes : ∀ P, map f eq (u₀ P) = u (map f eq P)) (P : W₀.toAffine.Point) (n : ℕ) :
    map f eq (u₀^[n] P) = u^[n] (map f eq P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', commutes, ih]

theorem map_translation (f : E →+* K) (eq : W₀.map f = W) (Q S : W₀.toAffine.Point) (n : ℕ) :
    map f eq (Q + n • S) = map f eq Q + n • map f eq S := by
  rw [map_add, map_nsmul]

theorem translation_iterate (f : E →+* K) (eq : W₀.map f = W) (Q S : W₀.toAffine.Point) (n : ℕ) :
    map f eq ((fun P => P + S)^[n] Q) =
      (fun P => P + map f eq S)^[n] (map f eq Q) :=
  map_iterate f eq (fun P => P + S) (fun P => P + map f eq S) (fun P => map_add _ P S) Q n

theorem mem_image_iff [DecidableEq W₀.toAffine.Point] (f : E →+* K) (eq : W₀.map f = W)
    (target : Finset W.toAffine.Point) (lift : W.toAffine.Point → W₀.toAffine.Point)
    (recover : ∀ P ∈ target, map f eq (lift P) = P) (Q : W₀.toAffine.Point) :
    Q ∈ target.image lift ↔ map f eq Q ∈ target := by
  constructor
  · intro h
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp h
    rwa [recover P hp]
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, map_injective f eq (recover _ h)⟩

theorem translation_mem_iff [DecidableEq W₀.toAffine.Point] (f : E →+* K)
    (eq : W₀.map f = W) (target : Finset W.toAffine.Point)
    (lift : W.toAffine.Point → W₀.toAffine.Point)
    (recover : ∀ P ∈ target, map f eq (lift P) = P) (Q S : W₀.toAffine.Point) (n : ℕ) :
    Q + n • S ∈ target.image lift ↔ map f eq Q + n • map f eq S ∈ target := by
  rw [mem_image_iff f eq target lift recover, map_translation]

end Q476.CurveEllipticBaseChange
