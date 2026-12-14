import Q472.FieldModel.Normal

/-!
Executable arithmetic for the power basis used by the spectral certificate search.
The computational input is the coefficient list and the dimension. Irreducibility
and the degree equality justify termination. All search tests use rational lists.
-/

namespace Q472.FieldModel.Operations

open Normal

variable (p : List ℚ) (n : ℕ)

private def trial (n k : ℕ) : (Fin n → ℚ) × List ℚ :=
  (Encodable.decode (α := (Fin n → ℚ) × List ℚ) k).getD (0, [])

section Search

variable (f : (Fin n → ℚ) → List ℚ) (g : List ℚ)

/-- A certificate for the congruence `f v = g mod p` includes the quotient. -/
private def test (k : ℕ) : Bool :=
  Lists.eqb (Lists.sub g (f (trial n k).1)) (Lists.mul p (trial n k).2)

private theorem test_iff (k : ℕ) :
    test p n f g k = true ↔
      Lists.poly g - Lists.poly (f (trial n k).1) =
        Lists.poly p * Lists.poly (trial n k).2 := by
  rw [test, Lists.eqb_iff, Lists.poly_sub, Lists.poly_mul]

variable (h : ∃ v, AdjoinRoot.mk (Lists.poly p) (Lists.poly (f v)) =
    AdjoinRoot.mk (Lists.poly p) (Lists.poly g))

include h in
private theorem succeeds : ∃ k, test p n f g k = true := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp hv.symm
  obtain ⟨l, hl⟩ := Lists.poly_surjective q
  have ht : trial n (Encodable.encode (v, l)) = (v, l) := by
    simp [trial, Encodable.encodek]
  refine ⟨Encodable.encode (v, l), (test_iff p n f g _).mpr ?_⟩
  rw [ht]
  exact hq.trans (congrArg (Lists.poly p * ·) hl.symm)

private def search : Fin n → ℚ :=
  (trial n (Nat.find (succeeds p n f g h))).1

private theorem search_spec :
    AdjoinRoot.mk (Lists.poly p) (Lists.poly (f (search p n f g h))) =
      AdjoinRoot.mk (Lists.poly p) (Lists.poly g) := by
  have ht := (test_iff p n f g _).mp (Nat.find_spec (succeeds p n f g h))
  symm
  apply AdjoinRoot.mk_eq_mk.mpr
  exact ⟨Lists.poly (trial n (Nat.find (succeeds p n f g h))).2, ht⟩

end Search

variable [Fact (Irreducible (Lists.poly p))] (hd : (Lists.poly p).natDegree = n)

def reduce (g : List ℚ) : Fin n → ℚ :=
  search p n List.ofFn g ((bijective p n hd).surjective (AdjoinRoot.mk _ (Lists.poly g)))

theorem value_reduce (g : List ℚ) :
    value p (reduce p n hd g) = AdjoinRoot.mk (Lists.poly p) (Lists.poly g) :=
  search_spec p n List.ofFn g ((bijective p n hd).surjective (AdjoinRoot.mk _ (Lists.poly g)))

def zero : Fin n → ℚ := reduce p n hd []

def one : Fin n → ℚ := reduce p n hd [1]

def rat (r : ℚ) : Fin n → ℚ := reduce p n hd [r]

theorem value_zero : value p (zero p n hd) = 0 := by
  rw [zero, value_reduce, Lists.poly_nil, map_zero]

theorem value_one : value p (one p n hd) = 1 := by
  rw [one, value_reduce, show Lists.poly [(1 : ℚ)] = 1 by simp, map_one]

theorem value_rat (r : ℚ) :
    value p (rat p n hd r) = algebraMap ℚ (AdjoinRoot (Lists.poly p)) r := by
  rw [rat, value_reduce, show Lists.poly [r] = Polynomial.C r by simp] <;> rfl

def add (x y : Fin n → ℚ) : Fin n → ℚ :=
  reduce p n hd (Lists.add (List.ofFn x) (List.ofFn y))

def sub (x y : Fin n → ℚ) : Fin n → ℚ :=
  reduce p n hd (Lists.sub (List.ofFn x) (List.ofFn y))

def neg (x : Fin n → ℚ) : Fin n → ℚ := sub p n hd (zero p n hd) x

def mul (x y : Fin n → ℚ) : Fin n → ℚ :=
  reduce p n hd (Lists.mul (List.ofFn x) (List.ofFn y))

theorem value_add (x y : Fin n → ℚ) :
    value p (add p n hd x y) = value p x + value p y := by
  rw [add, value_reduce, Lists.poly_add, map_add] <;> rfl

theorem value_sub (x y : Fin n → ℚ) :
    value p (sub p n hd x y) = value p x - value p y := by
  rw [sub, value_reduce, Lists.poly_sub, map_sub] <;> rfl

theorem value_neg (x : Fin n → ℚ) :
    value p (neg p n hd x) = -value p x := by
  rw [neg, value_sub, value_zero, zero_sub]

theorem value_mul (x y : Fin n → ℚ) :
    value p (mul p n hd x y) = value p x * value p y := by
  rw [mul, value_reduce, Lists.poly_mul, map_mul] <;> rfl

private theorem value_ne_zero (x : Fin n → ℚ) (hx : x ≠ zero p n hd) :
    value p x ≠ 0 := by
  intro h
  exact hx ((bijective p n hd).injective (h.trans (value_zero p n hd).symm))

private theorem inverse_exists (x : Fin n → ℚ) (hx : x ≠ zero p n hd) :
    ∃ v : Fin n → ℚ, AdjoinRoot.mk (Lists.poly p)
      (Lists.poly (Lists.mul (List.ofFn x) (List.ofFn v))) =
      AdjoinRoot.mk (Lists.poly p) (Lists.poly [1]) := by
  obtain ⟨v, hv⟩ := (bijective p n hd).surjective (value p x)⁻¹
  refine ⟨v, ?_⟩
  rw [Lists.poly_mul, map_mul, show Lists.poly [(1 : ℚ)] = 1 by simp, map_one]
  change value p x * value p v = 1
  rw [hv, mul_inv_cancel₀ (value_ne_zero p n hd x hx)]

def inv (x : Fin n → ℚ) : Fin n → ℚ :=
  if hx : x = zero p n hd then zero p n hd
  else search p n (fun v => Lists.mul (List.ofFn x) (List.ofFn v)) [1]
    (inverse_exists p n hd x hx)

theorem value_inv (x : Fin n → ℚ) :
    value p (inv p n hd x) = (value p x)⁻¹ := by
  by_cases hx : x = zero p n hd
  · rw [inv, dif_pos hx, hx, value_zero, inv_zero]
  · have ht := search_spec p n (fun v => Lists.mul (List.ofFn x) (List.ofFn v)) [1]
      (inverse_exists p n hd x hx)
    rw [Lists.poly_mul, map_mul, show Lists.poly [(1 : ℚ)] = 1 by simp, map_one] at ht
    apply mul_left_cancel₀ (value_ne_zero p n hd x hx)
    rw [mul_inv_cancel₀ (value_ne_zero p n hd x hx), inv, dif_neg hx]
    exact ht

end Q472.FieldModel.Operations
