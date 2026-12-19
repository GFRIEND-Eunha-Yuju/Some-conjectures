import Mathlib.Logic.Equiv.Defs

namespace Q478.Hodge

universe u v w t

/-- Pointwise transport on the atlas over the smooth open. The existence of
arrows over the double intersection and triviality of inertia are geometric
inputs. This construction concerns fibres, without analytic local triviality. -/
structure AtlasTransport {U : Type u} {V : Type v} (π : U → V) (F : U → Type w)
    (Arrow : U → U → Type t) where
  lift : ∀ {x y}, π x = π y → Nonempty (Arrow x y)
  reverse : ∀ {x y}, Arrow x y → Arrow y x
  compose : ∀ {x y z}, Arrow x y → Arrow y z → Arrow x z
  move : ∀ {x y}, Arrow x y → F x ≃ F y
  chain : ∀ {x y z} (a : Arrow x y) (b : Arrow y z) (s : F x),
    move (compose a b) s = move b (move a s)
  inertia : ∀ {x} (a : Arrow x x) (s : F x), move a s = s

namespace AtlasTransport

variable {U : Type u} {V : Type v} {π : U → V} {F : U → Type w}
  {Arrow : U → U → Type t} (D : AtlasTransport π F Arrow)

theorem parallel_arrows {x y : U} (a b : Arrow x y) (s : F x) :
    D.move a s = D.move b s := by
  apply (D.move (D.reverse a)).injective
  rw [← D.chain, ← D.chain, D.inertia, D.inertia]

/-- Transport on the double intersection. -/
noncomputable def transition {x y : U} (h : π x = π y) : F x ≃ F y :=
  D.move (Classical.choice (D.lift h))

theorem transition_apply {x y : U} (h : π x = π y) (a : Arrow x y) (s : F x) :
    D.transition h s = D.move a s :=
  D.parallel_arrows (Classical.choice (D.lift h)) a s

theorem diagonal (x : U) (s : F x) :
    D.transition (x := x) (y := x) rfl s = s :=
  D.inertia (Classical.choice (D.lift (x := x) (y := x) rfl)) s

theorem triple {x y z : U} (h : π x = π y) (k : π y = π z) (s : F x) :
    D.transition (h.trans k) s = D.transition k (D.transition h s) := by
  let a := Classical.choice (D.lift h)
  let b := Classical.choice (D.lift k)
  exact (D.transition_apply (h.trans k) (D.compose a b) s).trans (D.chain a b s)

/-- Compatible tuples over one coarse point. -/
def descended (p : V) :=
  {f : ∀ x : {x : U // π x = p}, F x.val //
    ∀ x y : {x : U // π x = p},
      D.transition (x.property.trans y.property.symm) (f x) = f y}

/-- Evaluation identifies the descended fibre with any atlas fibre over it. -/
noncomputable def evaluate (x : U) : D.descended (π x) ≃ F x where
  toFun f := f.val ⟨x, rfl⟩
  invFun s := ⟨fun y => D.transition y.property.symm s, by
    intro y z
    exact (D.triple y.property.symm (y.property.trans z.property.symm) s).symm⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    exact f.property ⟨x, rfl⟩ y
  right_inv s := D.diagonal x s

end AtlasTransport
end Q478.Hodge
