import Q473.Height.Evaluation

/-!
# Evaluation at points of regularity

The value assigned at a pole is arbitrary. For each ring relation we restrict
to the intersection of the regularity sets for its inputs and its output.
-/

open Filter

namespace Q473.Height

variable {F P k ι : Type*} [Field F] [Field k]

/-- The evaluation rules on the domains of regularity of rational functions. -/
structure RegularEval (R : F → P → Prop) (eval : F → P → k) : Prop where
  zero (p : P) : R 0 p → eval 0 p = 0
  one (p : P) : R 1 p → eval 1 p = 1
  add (x y : F) (p : P) : R x p → R y p → R (x + y) p →
    eval (x + y) p = eval x p + eval y p
  mul (x y : F) (p : P) : R x p → R y p → R (x * y) p →
    eval (x * y) p = eval x p * eval y p

variable {R : F → P → Prop} {eval : F → P → k} {l : Filter ι}

/-- Pointwise eventual regularity gives each fixed ring relation eventually. -/
theorem RegularEval.isEval (h : RegularEval R eval) (u : ι → P)
    (hreg : ∀ x, ∀ᶠ i in l, R x (u i)) :
    IsEval l (fun x i => eval x (u i)) where
  zero := (hreg 0).mono fun i hi => h.zero (u i) hi
  one := (hreg 1).mono fun i hi => h.one (u i) hi
  add x y := by
    filter_upwards [hreg x, hreg y, hreg (x + y)] with i hx hy hs
    exact h.add x y (u i) hx hy hs
  mul x y := by
    filter_upwards [hreg x, hreg y, hreg (x * y)] with i hx hy hp
    exact h.mul x y (u i) hx hy hp

end Q473.Height
