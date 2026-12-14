import Q472.FieldModel.Lists
import Q472.FieldModel.Lift

/-!
Rows are coefficients in ascending powers of X. Each row is a rational
coefficient list in ascending powers of T. All executable operations use
rational arithmetic alone.
-/

namespace Q472.FieldModel.Roots

open Polynomial

private noncomputable def unpack (rows : List (List ℚ)) : Polynomial (Polynomial ℚ) :=
  Lists.poly (rows.map Lists.poly)

@[simp] private theorem unpack_nil : unpack [] = 0 := by
  simp [unpack]

@[simp] private theorem unpack_cons (a : List ℚ) (rows : List (List ℚ)) :
    unpack (a :: rows) = C (Lists.poly a) + X * unpack rows := by
  simp [unpack]

private def plus : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => Lists.add a b :: plus u v

private theorem unpack_plus (u v : List (List ℚ)) :
    unpack (plus u v) = unpack u + unpack v := by
  induction u generalizing v with
  | nil => simp [plus]
  | cons a u ih =>
    cases v with
    | nil => simp [plus]
    | cons b v =>
      simp only [plus, unpack_cons, Lists.poly_add, _root_.map_add, ih]
      ring

private def scale (r : List ℚ) (u : List (List ℚ)) : List (List ℚ) :=
  u.map (Lists.mul r)

private theorem unpack_scale (r : List ℚ) (u : List (List ℚ)) :
    unpack (scale r u) = C (Lists.poly r) * unpack u := by
  unfold scale
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, unpack_cons, Lists.poly_mul, _root_.map_mul, ih]
    ring

private def product : List (List ℚ) → List (List ℚ)
  | [] => [[1]]
  | r :: rs =>
    let v := product rs
    plus ([] :: v) (scale (Lists.sub [] r) v)

private theorem unpack_product (rs : List (List ℚ)) :
    unpack (product rs) =
      ((rs.map Lists.poly).map (fun a => X - C a)).prod := by
  induction rs with
  | nil => simp [product]
  | cons r rs ih =>
    simp only [product, unpack_plus, unpack_cons, Lists.poly_nil, unpack_scale,
      Lists.poly_sub, _root_.map_zero, _root_.map_sub, List.map_cons, List.prod_cons, ih]
    ring

private theorem unpack_base (f : List ℚ) :
    unpack (f.map (fun a => [a])) = (Lists.poly f).map (C : ℚ →+* Polynomial ℚ) := by
  induction f with
  | nil => simp
  | cons a f ih => simp [ih]

private def isZero : List (List ℚ) → Bool
  | [] => true
  | a :: u => Lists.eqb a [] && isZero u

private theorem isZero_iff (u : List (List ℚ)) : isZero u = true ↔ unpack u = 0 := by
  induction u with
  | nil => simp [isZero]
  | cons a u ih =>
    simp only [isZero, Bool.and_eq_true, Lists.eqb_iff, Lists.poly_nil, ih, unpack_cons]
    constructor
    · rintro ⟨ha, hu⟩
      simp [ha, hu]
    · intro h
      have ha : Lists.poly a = 0 := by
        simpa using congrArg Polynomial.constantCoeff h
      rw [ha, _root_.map_zero, zero_add] at h
      exact ⟨ha, (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero⟩

/-- Test the residual f(X) - (∏ (X - r(T)) + p(T) q(X,T)). -/
def check (f p : List ℚ) (roots qs : List (List ℚ)) : Bool :=
  isZero (plus (f.map (fun a => [a]))
    (scale [-1] (plus (product roots) (scale p qs))))

theorem check_iff (f p : List ℚ) (roots qs : List (List ℚ)) :
    check f p roots qs = true ↔
      (Lists.poly f).map (C : ℚ →+* Polynomial ℚ) =
        ((roots.map Lists.poly).map (fun a => X - C a)).prod +
          C (Lists.poly p) * Lists.poly (qs.map Lists.poly) := by
  rw [check, isZero_iff, unpack_plus, unpack_base, unpack_scale, unpack_plus,
    unpack_product, unpack_scale]
  simp only [Lists.poly_cons, Lists.poly_nil, mul_zero, add_zero, _root_.map_neg,
    _root_.map_one, unpack]
  constructor <;> intro h <;> linear_combination h

private theorem represent (l : List (Polynomial ℚ)) :
    ∃ t : List (List ℚ), t.map Lists.poly = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨u, hu⟩ := Lists.poly_surjective a
    obtain ⟨t, ht⟩ := ih
    exact ⟨u :: t, by rw [List.map_cons, hu, ht]⟩

theorem splits_iff (f p : List ℚ) [Fact (Irreducible (Lists.poly p))]
    (hf : (Lists.poly f).Monic) :
    ((Lists.poly f).map (algebraMap ℚ (AdjoinRoot (Lists.poly p)))).Splits ↔
      ∃ roots qs, check f p roots qs = true := by
  rw [Lift.lift_iff (Lists.poly p) (Lists.poly f) hf]
  constructor
  · rintro ⟨r, q, h⟩
    obtain ⟨roots, hr⟩ := represent r
    obtain ⟨l, hl⟩ := Lists.poly_surjective q
    obtain ⟨qs, hq⟩ := represent l
    refine ⟨roots, qs, ?_⟩
    rw [check_iff, hr, hq, hl]
    exact h
  · rintro ⟨roots, qs, h⟩
    exact ⟨roots.map Lists.poly, Lists.poly (qs.map Lists.poly),
      (check_iff f p roots qs).mp h⟩

end Q472.FieldModel.Roots
