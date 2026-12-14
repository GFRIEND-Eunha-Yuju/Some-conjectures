import Mathlib.Algebra.Field.Basic
import Mathlib.Computability.Primrec.List

/-! Straight-line arithmetic over a fixed primitive element. -/
namespace Q474.Decision.FieldCode
variable {K : Type*} [Field K]

abbrev Code := List ℕ

def instr (a : K) (s : List K) (i : ℕ) : List K :=
  match i, s with
  | 0, t => a :: t
  | 1, t => 1 :: t
  | 2, y :: x :: t => (x + y) :: t
  | 3, y :: x :: t => (x - y) :: t
  | 4, y :: x :: t => (x * y) :: t
  | 5, y :: x :: t => (x / y) :: t
  | 6, t => 0 :: t
  | n + 7, x :: t => (x ^ n) :: t
  | _, _ => []

def Represents (a : K) (p : Code) (x : K) : Prop :=
  ∀ s, p.foldl (instr a) s = x :: s

def binary (op : ℕ) (p q : Code) : Code := (p ++ q) ++ [op]
def power (p : Code) (n : ℕ) : Code := p ++ [n + 7]

theorem binary_primrec (op : ℕ) : Primrec₂ (binary op) := by
  exact Primrec₂.mk (Primrec.list_append.comp
    (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [op]))

theorem power_primrec : Primrec₂ power := by
  exact Primrec₂.mk (Primrec.list_append.comp Primrec.fst
    (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 7))
      (Primrec.const [])))

variable {a x y : K} {p q : Code}

theorem gen (a : K) : Represents a [0] a := fun _ => rfl
theorem one (a : K) : Represents a [1] 1 := fun _ => rfl
theorem zero (a : K) : Represents a [6] 0 := fun _ => rfl

theorem Represents.add (hp : Represents a p x) (hq : Represents a q y) :
    Represents a (binary 2 p q) (x + y) := by
  intro s
  simp only [binary, List.foldl_append, hp s, hq (x :: s)]
  rfl

theorem Represents.sub (hp : Represents a p x) (hq : Represents a q y) :
    Represents a (binary 3 p q) (x - y) := by
  intro s
  simp only [binary, List.foldl_append, hp s, hq (x :: s)]
  rfl

theorem Represents.mul (hp : Represents a p x) (hq : Represents a q y) :
    Represents a (binary 4 p q) (x * y) := by
  intro s
  simp only [binary, List.foldl_append, hp s, hq (x :: s)]
  rfl

theorem Represents.div (hp : Represents a p x) (hq : Represents a q y) :
    Represents a (binary 5 p q) (x / y) := by
  intro s
  simp only [binary, List.foldl_append, hp s, hq (x :: s)]
  rfl

theorem Represents.pow (hp : Represents a p x) (n : ℕ) :
    Represents a (power p n) (x ^ n) := by
  intro s
  simp only [power, List.foldl_append, hp s]
  rfl

end Q474.Decision.FieldCode
