import Q476.ClosureCompare

/-! Arithmetic on normalized terms. Each ring law is checked pointwise. -/
namespace Q476.Algo.Closure

open Filter MvPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Encodable K]

instance : Zero (F K) := ⟨mk (.const 0)⟩
instance : One (F K) := ⟨mk (.const 1)⟩
instance : Add (F K) := ⟨fun a b => mk (.add (term a) (term b))⟩
instance : Mul (F K) := ⟨fun a b => mk (.mul (term a) (term b))⟩
instance : Neg (F K) := ⟨fun a => mk (.mul (.const (-1)) (term a))⟩

theorem mk_zero : mk (.const (0 : K)) = 0 := rfl
theorem mk_one : mk (.const (1 : K)) = 1 := rfl

theorem mk_add (p q : PolyExpr ℕ K) : mk (.add p q) = mk p + mk q := by
  change mk (.add p q) = mk (.add (term (mk p)) (term (mk q)))
  refine mk_binary PolyExpr.add ?_ (mk_term (mk p)).symm (mk_term (mk q)).symm
  intro x a b c d ha hb
  simp only [PolyExpr.toMv, map_add, ha, hb]

theorem mk_mul (p q : PolyExpr ℕ K) : mk (.mul p q) = mk p * mk q := by
  change mk (.mul p q) = mk (.mul (term (mk p)) (term (mk q)))
  refine mk_binary PolyExpr.mul ?_ (mk_term (mk p)).symm (mk_term (mk q)).symm
  intro x a b c d ha hb
  simp only [PolyExpr.toMv, map_mul, ha, hb]

theorem mk_neg (p : PolyExpr ℕ K) : mk (.mul (.const (-1)) p) = -mk p := by
  change mk (.mul (.const (-1)) p) = mk (.mul (.const (-1)) (term (mk p)))
  rw [mk_mul, mk_mul, mk_term]

instance ring : CommRing (F K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    obtain ⟨r, rfl⟩ := mk_surjective z
    simp only [← mk_add]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, add_assoc]
  add_comm x y := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    simp only [← mk_add]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, add_comm]
  zero_add x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_zero, ← mk_add]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  add_zero x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_zero, ← mk_add]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  neg_add_cancel x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_zero, ← mk_neg, ← mk_add]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  mul_assoc x y z := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    obtain ⟨r, rfl⟩ := mk_surjective z
    simp only [← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, mul_assoc]
  mul_comm x y := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    simp only [← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, mul_comm]
  one_mul x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_one, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  mul_one x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_one, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  zero_mul x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_zero, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  mul_zero x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    simp only [← mk_zero, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv]
  left_distrib x y z := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    obtain ⟨r, rfl⟩ := mk_surjective z
    simp only [← mk_add, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, mul_add]
  right_distrib x y z := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨q, rfl⟩ := mk_surjective y
    obtain ⟨r, rfl⟩ := mk_surjective z
    simp only [← mk_add, ← mk_mul]
    apply mk_congr
    intro u
    simp [PolyExpr.toMv, add_mul]

theorem mk_pow (p : PolyExpr ℕ K) (n : ℕ) : mk (.pow p n) = mk p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← mk_one]
    apply mk_congr
    intro x
    simp [PolyExpr.toMv]
  | succ n ih =>
    rw [pow_succ, ← ih, ← mk_mul]
    apply mk_congr
    intro x
    simp [PolyExpr.toMv, pow_succ]

instance : Nontrivial (F K) := by
  refine ⟨0, 1, ?_⟩
  intro h
  obtain ⟨x, _, hx⟩ := comparisons K
  obtain ⟨n, hn⟩ := (hx (.const 0) (.const 1)).exists
  have he := hn.mp ((mk_eq (.const (0 : K)) (.const 1)).mp h)
  simpa [PolyExpr.toMv] using he

instance : NoZeroDivisors (F K) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    obtain ⟨p,rfl⟩ := mk_surjective a
    obtain ⟨q,rfl⟩ := mk_surjective b
    rw [← mk_mul, ← mk_zero] at h
    rw [← mk_zero, mk_eq, mk_eq]
    obtain ⟨x,_,hx⟩ := comparisons K
    obtain ⟨n,h₁,h₂,h₃⟩ := ((hx (.mul p q) (.const 0)).and
      ((hx p (.const 0)).and (hx q (.const 0)))).exists
    rw [h₂,h₃]
    simpa [PolyExpr.toMv, mul_eq_zero] using h₁.mp ((mk_eq _ _).mp h)

instance : IsDomain (F K) := {}

def embed (K : Type*) [Field K] [CharZero K] [DecidableEq K] [Encodable K] : K →+* F K where
  toFun a := mk (.const a)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    rw [← mk_add]
    apply mk_congr
    intro x
    simp [PolyExpr.toMv]
  map_mul' a b := by
    rw [← mk_mul]
    apply mk_congr
    intro x
    simp [PolyExpr.toMv]

instance : Algebra K (F K) := (embed K).toAlgebra

theorem mk_const (a : K) : mk (.const a) = algebraMap K (F K) a := rfl

instance : CharZero (F K) where
  cast_injective := by
    intro a b h
    apply Nat.cast_injective (R := K)
    apply (embed K).injective
    simpa only [map_natCast] using h

end Q476.Algo.Closure
