import Q474.Decision.FieldSemantics
import Q474.Decision.Rational
import Mathlib.Algebra.Algebra.Rat

/-! Synthetic division for the polynomial X^n minus the supplied relation.
The first component is the remainder. The second holds the quotient in ascending order. -/
namespace Q474.Decision.FieldCode

def rationalInstruction (q : Rational.Code) : Code :=
  binary 5 (binary 3 (natCode q.1) (natCode q.2.1)) (natCode (Rational.den q))

theorem rationalInstruction_primrec : Primrec rationalInstruction :=
  (binary_primrec 5).comp
    ((binary_primrec 3).comp (natCode_primrec.comp Primrec.fst)
      (natCode_primrec.comp (Primrec.fst.comp Primrec.snd)))
    (natCode_primrec.comp Rational.den_primrec)

def syntheticCodes (rel : List Rational.Code) : Code × List Code :=
  rel.foldr (fun c t =>
    (binary 3 (binary 4 [0] t.1) (rationalInstruction c), t.1 :: t.2)) ([1], [])

theorem syntheticCodes_primrec : Primrec syntheticCodes := by
  have h : Primrec₂ (fun (_ : List Rational.Code) (t : Rational.Code × Code × List Code) =>
      (binary 3 (binary 4 [0] t.2.1) (rationalInstruction t.1), t.2.1 :: t.2.2)) := by
    have hc : Primrec (fun z : List Rational.Code × Rational.Code × Code × List Code =>
        z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk (((binary_primrec 3).comp
      ((binary_primrec 4).comp (Primrec.const [0]) hc)
      (rationalInstruction_primrec.comp (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.list_cons.comp hc (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldr Primrec.id (Primrec.const ([1], [])) h

def atGenerator (cs : List Code) : Code :=
  cs.foldr (fun c acc => binary 2 c (binary 4 [0] acc)) [6]

theorem atGenerator_primrec : Primrec atGenerator := by
  have h : Primrec₂ (fun (_ : List Code) (t : Code × Code) =>
      binary 2 t.1 (binary 4 [0] t.2)) :=
    Primrec₂.mk ((binary_primrec 2).comp (Primrec.fst.comp Primrec.snd)
      ((binary_primrec 4).comp (Primrec.const [0]) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr Primrec.id (Primrec.const [6]) h

/-- Divide each quotient coefficient by the value of that quotient at the generator. -/
def dualCodes (rel : List Rational.Code) : List Code :=
  let cs := (syntheticCodes rel).2
  cs.map fun c => binary 5 c (atGenerator cs)

theorem dualCodes_primrec : Primrec dualCodes := by
  have hc : Primrec (fun rel : List Rational.Code => (syntheticCodes rel).2) :=
    Primrec.snd.comp syntheticCodes_primrec
  have h : Primrec₂ (fun (rel : List Rational.Code) (c : Code) =>
      binary 5 c (atGenerator (syntheticCodes rel).2)) :=
    Primrec₂.mk ((binary_primrec 5).comp Primrec.snd
      (atGenerator_primrec.comp (hc.comp Primrec.fst)))
  exact Primrec.list_map hc h

variable {K : Type*} [Field K]

theorem atGenerator_represents {a : K} {cs : List Code} {vs : List K}
    (h : List.Forall₂ (Represents a) cs vs) :
    Represents a (atGenerator cs) (Q474.Decision.horner a vs) := by
  induction h with
  | nil => exact zero a
  | cons h _ ih => exact h.add ((gen a).mul ih)

variable [CharZero K]

theorem rationalInstruction_represents (a : K) (q : Rational.Code) :
    Represents a (rationalInstruction q) (Rational.decode q : K) := by
  simp only [Rational.decode, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
  exact ((natCode_represents a q.1).sub (natCode_represents a q.2.1)).div
    (natCode_represents a (Rational.den q))

def syntheticValues (a : K) (rel : List Rational.Code) : K × List K :=
  rel.foldr (fun c t => (a * t.1 - (Rational.decode c : K), t.1 :: t.2)) (1, [])

omit [CharZero K] in
theorem syntheticValues_length (a : K) (rel : List Rational.Code) :
    (syntheticValues a rel).2.length = rel.length := by
  induction rel with
  | nil => rfl
  | cons c rel ih => exact congrArg Nat.succ ih

theorem syntheticCodes_represents (a : K) (rel : List Rational.Code) :
    Represents a (syntheticCodes rel).1 (syntheticValues a rel).1 ∧
    List.Forall₂ (Represents a) (syntheticCodes rel).2 (syntheticValues a rel).2 := by
  induction rel with
  | nil => exact ⟨one a, .nil⟩
  | cons c rel ih =>
    exact ⟨((gen a).mul ih.1).sub (rationalInstruction_represents a c), .cons ih.1 ih.2⟩

theorem dualCodes_values (a : K) (rel : List Rational.Code) :
    List.Forall₂ (Represents a) (dualCodes rel)
      ((syntheticValues a rel).2.map fun c => c / Q474.Decision.horner a (syntheticValues a rel).2) := by
  have h := (syntheticCodes_represents a rel).2
  have hd := atGenerator_represents h
  suffices aux : ∀ (cs : List Code) (vs : List K), List.Forall₂ (Represents a) cs vs →
      List.Forall₂ (Represents a)
        (cs.map fun c => binary 5 c (atGenerator (syntheticCodes rel).2))
        (vs.map fun c => c / Q474.Decision.horner a (syntheticValues a rel).2) from
    aux _ _ h
  intro cs vs hcs
  induction hcs with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (hc.div hd) ih

end Q474.Decision.FieldCode
