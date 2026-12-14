import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-! Every triple is valid.  Arithmetic does not need canonical representatives. -/
namespace Q474.Decision.Rational

abbrev Code := ℕ × ℕ × ℕ

def den (p : Code) : ℕ := p.2.2 + 1

def decode (p : Code) : ℚ := ((p.1 : ℚ) - p.2.1) / den p

private def pack (u v d : ℕ) : Code := (u, v, d - 1)

private theorem decode_pack (u v d : ℕ) (hd : 0 < d) :
    decode (pack u v d) = ((u : ℚ) - v) / d := by
  simp only [decode, den, pack, Nat.sub_add_cancel hd]

theorem decode_surjective : Function.Surjective decode := by
  intro q
  refine ⟨pack q.num.toNat (-q.num).toNat q.den, ?_⟩
  have h : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have h' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by
    simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) h
  rw [decode_pack _ _ _ (Nat.pos_of_ne_zero q.den_ne_zero), h', Rat.num_div_den]

def ofNat (n : ℕ) : Code := (n, 0, 0)
def zero : Code := ofNat 0
def one : Code := ofNat 1
def neg (a : Code) : Code := (a.2.1, a.1, a.2.2)

def add (a b : Code) : Code :=
  pack (a.1 * den b + b.1 * den a) (a.2.1 * den b + b.2.1 * den a) (den a * den b)

def sub (a b : Code) : Code := add a (neg b)

def mul (a b : Code) : Code :=
  pack (a.1 * b.1 + a.2.1 * b.2.1) (a.1 * b.2.1 + a.2.1 * b.1) (den a * den b)

/-- Total inversion, including the value zero at zero. -/
def inv (a : Code) : Code :=
  if a.2.1 < a.1 then pack (den a) 0 (a.1 - a.2.1)
  else if a.1 < a.2.1 then pack 0 (den a) (a.2.1 - a.1)
  else zero

def div (a b : Code) : Code := mul a (inv b)
def isZero (a : Code) : Bool := decide (a.1 = a.2.1)
def equal (a b : Code) : Bool := isZero (sub a b)

theorem den_pos (a : Code) : 0 < den a := Nat.succ_pos _

private theorem den_ne (a : Code) : (den a : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (den_pos a))

@[simp] theorem decode_ofNat (n : ℕ) : decode (ofNat n) = n := by
  simp [ofNat, decode, den]

@[simp] theorem decode_zero : decode zero = 0 := by simp [zero]
@[simp] theorem decode_one : decode one = 1 := by simp [one]

@[simp] theorem decode_neg (a : Code) : decode (neg a) = -decode a := by
  simp only [decode, den, neg, ← neg_div, neg_sub]

@[simp] theorem decode_add (a b : Code) : decode (add a b) = decode a + decode b := by
  rw [add, decode_pack _ _ _ (Nat.mul_pos (den_pos a) (den_pos b)), decode, decode,
    div_add_div _ _ (den_ne a) (den_ne b)]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

@[simp] theorem decode_sub (a b : Code) : decode (sub a b) = decode a - decode b := by
  rw [sub, decode_add, decode_neg, sub_eq_add_neg]

@[simp] theorem decode_mul (a b : Code) : decode (mul a b) = decode a * decode b := by
  rw [mul, decode_pack _ _ _ (Nat.mul_pos (den_pos a) (den_pos b)), decode, decode,
    div_mul_div_comm]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

@[simp] theorem decode_inv (a : Code) : decode (inv a) = (decode a)⁻¹ := by
  unfold inv
  split
  · next h =>
      rw [decode_pack _ _ _ (Nat.sub_pos_of_lt h), decode, Nat.cast_sub h.le,
        Nat.cast_zero, sub_zero, inv_div]
  · next h =>
      split
      · next h' =>
          rw [decode_pack _ _ _ (Nat.sub_pos_of_lt h'), decode, Nat.cast_sub h'.le,
            Nat.cast_zero, zero_sub, inv_div, ← neg_sub (a.1 : ℚ) (a.2.1 : ℚ), neg_div_neg_eq]
      · next h' =>
          have he := Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_not_gt h')
          rw [decode_zero, decode, he, sub_self, zero_div, inv_zero]

@[simp] theorem decode_div (a b : Code) : decode (div a b) = decode a / decode b := by
  rw [div, decode_mul, decode_inv, div_eq_mul_inv]

@[simp] theorem isZero_iff (a : Code) : isZero a = true ↔ decode a = 0 := by
  simp [isZero, decode, div_eq_zero_iff, Nat.ne_of_gt (den_pos a), sub_eq_zero]

@[simp] theorem equal_iff (a b : Code) : equal a b = true ↔ decode a = decode b := by
  rw [equal, isZero_iff, decode_sub, sub_eq_zero]

private theorem pack_primrec {α : Type} [Primcodable α] {u v d : α → ℕ}
    (hu : Primrec u) (hv : Primrec v) (hd : Primrec d) :
    Primrec (fun a => pack (u a) (v a) (d a)) :=
  hu.pair (hv.pair (Primrec.nat_sub.comp hd (Primrec.const 1)))

private theorem pos_primrec : Primrec (fun a : Code => a.1) := Primrec.fst
private theorem minus_primrec : Primrec (fun a : Code => a.2.1) := Primrec.fst.comp Primrec.snd

theorem den_primrec : Primrec den :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)

theorem ofNat_primrec : Primrec ofNat := Primrec.id.pair (Primrec.const (0, 0))

theorem neg_primrec : Primrec neg :=
  minus_primrec.pair (pos_primrec.pair (Primrec.snd.comp Primrec.snd))

set_option maxHeartbeats 1600000 in
theorem add_primrec : Primrec₂ add := by
  have h (g : Code → ℕ) (hg : Primrec g) :
      Primrec (fun p : Code × Code => g p.1 * den p.2 + g p.2 * den p.1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hg.comp Primrec.fst) (den_primrec.comp Primrec.snd))
      (Primrec.nat_mul.comp (hg.comp Primrec.snd) (den_primrec.comp Primrec.fst))
  apply Primrec₂.mk
  unfold add
  refine pack_primrec (α := Code × Code) ?_ ?_ ?_
  · exact h (fun a => a.1) pos_primrec
  · exact h (fun a => a.2.1) minus_primrec
  · exact Primrec.nat_mul.comp (den_primrec.comp Primrec.fst) (den_primrec.comp Primrec.snd)

theorem sub_primrec : Primrec₂ sub :=
  Primrec₂.mk (add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd))

set_option maxHeartbeats 1600000 in
theorem mul_primrec : Primrec₂ mul := by
  have h (g k : Code → ℕ) (hg : Primrec g) (hk : Primrec k) :
      Primrec (fun p : Code × Code => g p.1 * k p.2) :=
    Primrec.nat_mul.comp (hg.comp Primrec.fst) (hk.comp Primrec.snd)
  apply Primrec₂.mk
  unfold mul
  refine pack_primrec (α := Code × Code) ?_ ?_ ?_
  · exact Primrec.nat_add.comp (h (·.1) (·.1) pos_primrec pos_primrec)
      (h (·.2.1) (·.2.1) minus_primrec minus_primrec)
  · exact Primrec.nat_add.comp (h (·.1) (·.2.1) pos_primrec minus_primrec)
      (h (·.2.1) (·.1) minus_primrec pos_primrec)
  · exact h den den den_primrec den_primrec

theorem inv_primrec : Primrec inv := by
  unfold inv
  exact Primrec.ite (Primrec.nat_lt.comp minus_primrec pos_primrec)
    (pack_primrec den_primrec (Primrec.const 0) (Primrec.nat_sub.comp pos_primrec minus_primrec))
    (Primrec.ite (Primrec.nat_lt.comp pos_primrec minus_primrec)
      (pack_primrec (Primrec.const 0) den_primrec (Primrec.nat_sub.comp minus_primrec pos_primrec))
      (Primrec.const zero))

theorem div_primrec : Primrec₂ div :=
  Primrec₂.mk (mul_primrec.comp Primrec.fst (inv_primrec.comp Primrec.snd))

theorem isZero_primrec : Primrec isZero :=
  PrimrecPred.decide (Primrec.eq.comp pos_primrec minus_primrec)

theorem equal_primrec : Primrec₂ equal :=
  Primrec₂.mk (isZero_primrec.comp (sub_primrec.comp Primrec.fst Primrec.snd))

end Q474.Decision.Rational
