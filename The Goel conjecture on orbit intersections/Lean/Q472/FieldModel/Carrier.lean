import Q472.FieldModel.Operations

/-!
Rational power-basis coordinates with executable field operations.
The quotient and the inverse of its coordinate bijection occur only in
the semantics. All operations in the field instance run on coordinates.
-/

namespace Q472.FieldModel

structure Carrier (p : List ℚ) (n : ℕ) (hd : (Lists.poly p).natDegree = n) where
  data : Fin n → ℚ

namespace Carrier

variable (p : List ℚ) (n : ℕ) (hd : (Lists.poly p).natDegree = n)

def coordinates : Carrier p n hd ≃ (Fin n → ℚ) where
  toFun x := x.data
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Encodable (Carrier p n hd) :=
  Encodable.ofEquiv (Fin n → ℚ) (coordinates p n hd)

instance : DecidableEq (Carrier p n hd) := fun x y =>
  decidable_of_iff (x.data = y.data) (coordinates p n hd).injective.eq_iff

noncomputable def value (x : Carrier p n hd) : AdjoinRoot (Lists.poly p) :=
  Normal.value p x.data

variable [Fact (Irreducible (Lists.poly p))]

theorem bijective : Function.Bijective (value p n hd) :=
  (Normal.bijective p n hd).comp (coordinates p n hd).bijective

theorem injective : Function.Injective (value p n hd) :=
  (bijective p n hd).injective

instance : Zero (Carrier p n hd) := ⟨⟨Operations.zero p n hd⟩⟩
instance : One (Carrier p n hd) := ⟨⟨Operations.one p n hd⟩⟩
instance : Add (Carrier p n hd) := ⟨fun x y => ⟨Operations.add p n hd x.data y.data⟩⟩
instance : Mul (Carrier p n hd) := ⟨fun x y => ⟨Operations.mul p n hd x.data y.data⟩⟩
instance : Neg (Carrier p n hd) := ⟨fun x => ⟨Operations.neg p n hd x.data⟩⟩
instance : Sub (Carrier p n hd) := ⟨fun x y => ⟨Operations.sub p n hd x.data y.data⟩⟩
instance : Inv (Carrier p n hd) := ⟨fun x => ⟨Operations.inv p n hd x.data⟩⟩

@[simp] theorem value_zero : value p n hd 0 = 0 := Operations.value_zero p n hd
@[simp] theorem value_one : value p n hd 1 = 1 := Operations.value_one p n hd

@[simp] theorem value_add (x y : Carrier p n hd) :
    value p n hd (x + y) = value p n hd x + value p n hd y :=
  Operations.value_add p n hd x.data y.data

@[simp] theorem value_mul (x y : Carrier p n hd) :
    value p n hd (x * y) = value p n hd x * value p n hd y :=
  Operations.value_mul p n hd x.data y.data

@[simp] theorem value_neg (x : Carrier p n hd) :
    value p n hd (-x) = -value p n hd x :=
  Operations.value_neg p n hd x.data

@[simp] theorem value_sub (x y : Carrier p n hd) :
    value p n hd (x - y) = value p n hd x - value p n hd y :=
  Operations.value_sub p n hd x.data y.data

@[simp] theorem value_inv (x : Carrier p n hd) :
    value p n hd x⁻¹ = (value p n hd x)⁻¹ :=
  Operations.value_inv p n hd x.data

instance instField : Field (Carrier p n hd) where
  zero := 0
  one := 1
  add x y := x + y
  mul x y := x * y
  neg x := -x
  sub x y := x - y
  inv x := x⁻¹
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  add_assoc x y z := by
    apply injective p n hd
    simp only [value_add, add_assoc]
  add_comm x y := by
    apply injective p n hd
    simp only [value_add, add_comm]
  zero_add x := by
    apply injective p n hd
    rw [value_add, value_zero, zero_add]
  add_zero x := by
    apply injective p n hd
    rw [value_add, value_zero, add_zero]
  neg_add_cancel x := by
    apply injective p n hd
    rw [value_add, value_neg, neg_add_cancel, value_zero]
  sub_eq_add_neg x y := by
    apply injective p n hd
    rw [value_sub, value_add, value_neg, sub_eq_add_neg]
  mul_assoc x y z := by
    apply injective p n hd
    simp only [value_mul, mul_assoc]
  mul_comm x y := by
    apply injective p n hd
    simp only [value_mul, mul_comm]
  one_mul x := by
    apply injective p n hd
    rw [value_mul, value_one, one_mul]
  mul_one x := by
    apply injective p n hd
    rw [value_mul, value_one, mul_one]
  zero_mul x := by
    apply injective p n hd
    rw [value_mul, value_zero, zero_mul]
  mul_zero x := by
    apply injective p n hd
    rw [value_mul, value_zero, mul_zero]
  left_distrib x y z := by
    apply injective p n hd
    simp only [value_mul, value_add, mul_add]
  right_distrib x y z := by
    apply injective p n hd
    simp only [value_mul, value_add, add_mul]
  exists_pair_ne := by
    refine ⟨0, 1, ?_⟩
    intro h
    have e := congrArg (value p n hd) h
    rw [value_zero, value_one] at e
    exact zero_ne_one e
  inv_zero := by
    apply injective p n hd
    rw [value_inv, value_zero, inv_zero]
  mul_inv_cancel x hx := by
    apply injective p n hd
    rw [value_mul, value_inv, value_one]
    apply mul_inv_cancel₀
    intro h
    exact hx (injective p n hd (h.trans (value_zero p n hd).symm))

/-- Semantic identification with the quotient field. -/
noncomputable def equiv : Carrier p n hd ≃+* AdjoinRoot (Lists.poly p) where
  toEquiv := Equiv.ofBijective (value p n hd) (bijective p n hd)
  map_add' := value_add p n hd
  map_mul' := value_mul p n hd

theorem equiv_apply (x : Carrier p n hd) :
    equiv p n hd x = Normal.value p x.data := rfl

end Carrier

end Q472.FieldModel
