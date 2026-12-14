import Q472.Presentation.Compile

/-!
The input boundary for the application to abelian varieties. Rigidity
yields the displayed four-term identity for each morphism. All arithmetic
besides the group operations and evaluation is supplied by rational lists
of preimages under multiplication by integers at least two.
-/

namespace Q472.Presentation

variable {G : Type*} [AddCommGroup G]

def AffineIdentity (f : G → G) : Prop :=
  ∀ x y, f (x + y) + f 0 = f x + f y

def additivePart (f : G → G) (hf : AffineIdentity f) : G →+ G where
  toFun x := f x - f 0
  map_zero' := sub_self _
  map_add' x y := by
    calc
      f (x + y) - f 0 = (f (x + y) + f 0) - f 0 - f 0 := by abel
      _ = f x - f 0 + (f y - f 0) := by rw [hf x y]; abel

theorem restore (f : G → G) (hf : AffineIdentity f) :
    (fun x => additivePart f hf x + f 0) = f := by
  funext x
  exact sub_add_cancel (f x) (f 0)

variable [DecidableEq G] [IsNoetherian ℤ G] (f g : G → G)
variable (hf : AffineIdentity f) (hg : AffineIdentity g)
variable (roots : ℕ → G → List G)
variable (spec : ∀ q : ℕ, 2 ≤ q → ∀ x y : G, y ∈ roots q x ↔ q • y = x)
variable (p q : G)

def compileMaps :=
  compileGroup (additivePart f hf) (additivePart g hg) (Fibres.ofNsmulRoots roots spec)
    p q (f 0) (g 0)

theorem compileMaps_spec (n m : ℕ) :
    f^[n] p = g^[m] q ↔
      ∃ c ∈ compileMaps f g hf hg roots spec p q, ∃ k l : ℕ,
        c.problem.Hit k l ∧ n = c.leftTime k ∧ m = c.rightTime l := by
  have h := compileGroup_spec (additivePart f hf) (additivePart g hg)
    (Fibres.ofNsmulRoots roots spec) p q (f 0) (g 0) n m
  rw [restore, restore] at h
  exact h

theorem compileMaps_hit :
    (∃ n m : ℕ, f^[n] p = g^[m] q) ↔
      ∃ c ∈ compileMaps f g hf hg roots spec p q, ∃ k l : ℕ, c.problem.Hit k l := by
  have h := compileGroup_hit (additivePart f hf) (additivePart g hg)
    (Fibres.ofNsmulRoots roots spec) p q (f 0) (g 0)
  rw [restore, restore] at h
  exact h

end Q472.Presentation
