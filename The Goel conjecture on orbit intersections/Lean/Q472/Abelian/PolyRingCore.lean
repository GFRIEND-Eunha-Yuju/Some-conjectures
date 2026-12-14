import Q472.Abelian.PolyRingRaw

/-!
Polynomial arithmetic on lists modulo equality of their coefficients.
The quotient erases well-definedness proofs. Equality descends from the
finite coefficient test and decoding accepts any list of terms.
-/
namespace Q472.Abelian.PolyRing

private def relation (K : Type*) [Field K] (d : ℕ) : Setoid (Raw K d) where
  r p q := Raw.value p = Raw.value q
  iseqv := ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

def Poly (K : Type*) [Field K] (d : ℕ) := Quotient (relation K d)

variable {K : Type*} [Field K] {d : ℕ}

def ofList (p : Raw K d) : Poly K d := Quotient.mk (relation K d) p

theorem exists_list (x : Poly K d) : ∃ p, ofList p = x :=
  Quotient.exists_rep x

noncomputable def value (x : Poly K d) : MvPolynomial (Fin d) K :=
  Quotient.liftOn x Raw.value (fun _ _ h => h)

theorem value_list (p : Raw K d) : value (ofList p) = Raw.value p := rfl

theorem injective : Function.Injective (value (K := K) (d := d)) := by
  intro x y h
  obtain ⟨p, rfl⟩ := exists_list x
  obtain ⟨q, rfl⟩ := exists_list y
  exact Quotient.sound (s := relation K d) h

theorem surjective : Function.Surjective (value (K := K) (d := d)) := by
  intro y
  obtain ⟨p, hp⟩ := Raw.surjective y
  exact ⟨ofList p, hp⟩

private def same [DecidableEq K] (x y : Poly K d) : Bool :=
  Quotient.liftOn₂ x y Raw.same (by
    intro a b c e h k
    apply Bool.eq_iff_iff.mpr
    rw [Raw.same_iff, Raw.same_iff]
    change Raw.value _ = Raw.value _ at h k
    rw [h, k])

private theorem same_iff [DecidableEq K] (x y : Poly K d) :
    same x y = true ↔ x = y := by
  rw [← injective.eq_iff]
  obtain ⟨p, rfl⟩ := exists_list x
  obtain ⟨q, rfl⟩ := exists_list y
  exact Raw.same_iff p q

instance [DecidableEq K] : DecidableEq (Poly K d) :=
  fun x y => decidable_of_iff _ (same_iff x y)

section Coding
variable [DecidableEq K] [Encodable K]

private def decode (K : Type*) [Field K] [Encodable K] (d k : ℕ) : Poly K d :=
  ofList ((Encodable.decode (α := Raw K d) k).getD [])

private theorem decodes (x : Poly K d) : ∃ k, decode K d k = x := by
  obtain ⟨p, rfl⟩ := exists_list x
  exact ⟨Encodable.encode p, by rw [decode, Encodable.encodek, Option.getD_some]⟩

instance : Encodable (Poly K d) where
  encode x := Nat.find (decodes x)
  decode k := some (decode K d k)
  encodek x := congrArg some (Nat.find_spec (decodes x))

end Coding

def constant (a : K) : Poly K d := ofList (Raw.constant a)

theorem value_constant (a : K) : value (constant a : Poly K d) = MvPolynomial.C a :=
  Raw.value_constant a

instance : Zero (Poly K d) := ⟨ofList []⟩
instance : One (Poly K d) := ⟨constant 1⟩

instance : Add (Poly K d) where
  add x y := Quotient.liftOn₂ x y (fun p q => ofList (p ++ q)) (by
    intro a b c e h k
    apply injective
    rw [value_list, value_list, Raw.value_append, Raw.value_append]
    change Raw.value _ = Raw.value _ at h k
    rw [h, k])

instance : Mul (Poly K d) where
  mul x y := Quotient.liftOn₂ x y (fun p q => ofList (Raw.multiply p q)) (by
    intro a b c e h k
    apply injective
    rw [value_list, value_list, Raw.value_multiply, Raw.value_multiply]
    change Raw.value _ = Raw.value _ at h k
    rw [h, k])

instance : Neg (Poly K d) := ⟨fun x => constant (-1) * x⟩
instance : Sub (Poly K d) := ⟨fun x y => x + -y⟩

@[simp] theorem value_zero : value (0 : Poly K d) = 0 := rfl

@[simp] theorem value_one : value (1 : Poly K d) = 1 := by
  change value (constant (1 : K) : Poly K d) = 1
  rw [value_constant, map_one]

@[simp] theorem value_add (x y : Poly K d) : value (x + y) = value x + value y := by
  obtain ⟨p, rfl⟩ := exists_list x
  obtain ⟨q, rfl⟩ := exists_list y
  exact Raw.value_append p q

@[simp] theorem value_mul (x y : Poly K d) : value (x * y) = value x * value y := by
  obtain ⟨p, rfl⟩ := exists_list x
  obtain ⟨q, rfl⟩ := exists_list y
  exact Raw.value_multiply p q

@[simp] theorem value_neg (x : Poly K d) : value (-x) = -value x := by
  change value (constant (-1 : K) * x) = _
  rw [value_mul, value_constant, map_neg, map_one, neg_one_mul]

instance : CommRing (Poly K d) where
  zero := 0
  one := 1
  add x y := x + y
  mul x y := x * y
  neg x := -x
  sub x y := x - y
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec
  add_assoc x y z := injective (by simp only [value_add, add_assoc])
  add_comm x y := injective (by simp only [value_add, add_comm])
  zero_add x := injective (by rw [value_add, value_zero, zero_add])
  add_zero x := injective (by rw [value_add, value_zero, add_zero])
  neg_add_cancel x := injective (by rw [value_add, value_neg, neg_add_cancel, value_zero])
  sub_eq_add_neg _ _ := rfl
  mul_assoc x y z := injective (by simp only [value_mul, mul_assoc])
  mul_comm x y := injective (by simp only [value_mul, mul_comm])
  one_mul x := injective (by rw [value_mul, value_one, one_mul])
  mul_one x := injective (by rw [value_mul, value_one, mul_one])
  zero_mul x := injective (by rw [value_mul, value_zero, zero_mul])
  mul_zero x := injective (by rw [value_mul, value_zero, mul_zero])
  left_distrib x y z := injective (by simp only [value_mul, value_add, mul_add])
  right_distrib x y z := injective (by simp only [value_mul, value_add, add_mul])

def constants (K : Type*) [Field K] (d : ℕ) : K →+* Poly K d where
  toFun := constant
  map_zero' := injective (by rw [value_constant, map_zero, value_zero])
  map_one' := rfl
  map_add' x y := injective (by simp only [value_constant, value_add, map_add])
  map_mul' x y := injective (by simp only [value_constant, value_mul, map_mul])

instance : Algebra K (Poly K d) := (constants K d).toAlgebra

theorem value_algebraMap (a : K) :
    value (algebraMap K (Poly K d) a) = MvPolynomial.C a :=
  value_constant a

noncomputable def equivalenceMap (K : Type*) [Field K] (d : ℕ) :
    Poly K d →ₐ[K] MvPolynomial (Fin d) K where
  toFun := value
  map_zero' := value_zero
  map_one' := value_one
  map_add' := value_add
  map_mul' := value_mul
  commutes' := value_algebraMap

noncomputable def equiv (K : Type*) [Field K] (d : ℕ) :
    Poly K d ≃ₐ[K] MvPolynomial (Fin d) K :=
  AlgEquiv.ofBijective (equivalenceMap K d) ⟨injective, surjective⟩

theorem equiv_apply (x : Poly K d) : equiv K d x = value x := rfl

end Q472.Abelian.PolyRing
