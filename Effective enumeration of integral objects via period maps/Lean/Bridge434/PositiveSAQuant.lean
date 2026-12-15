import PositiveSA
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sa_qe

/-- Transfer relative to an arbitrary context of algebraic parameters. -/
def Transfers {X Y : Type} [SACoord X] (i : Y → X) (p : X → Prop) (q : Y → Prop) : Prop :=
  SA ∅ p ∧ ∀ y, SA.Const ∅ (i y) → (p (i y) ↔ q y)

namespace Transfers
variable {X Y ι : Type} [SACoord X] [Finite ι] {i : Y → X}
  {p r : X → Prop} {q s : Y → Prop}

theorem atom (i : Y → X) (hp : SA ∅ p) : Transfers i p (fun y => p (i y)) :=
  ⟨hp, fun _ _ => Iff.rfl⟩

theorem neg (h : Transfers i p q) : Transfers i (fun x => ¬ p x) (fun y => ¬ q y) :=
  ⟨h.1.not, fun y hy => (h.2 y hy).not⟩

theorem conj (h : Transfers i p q) (g : Transfers i r s) :
    Transfers i (fun x => p x ∧ r x) (fun y => q y ∧ s y) :=
  ⟨h.1.and g.1, fun y hy => and_congr (h.2 y hy) (g.2 y hy)⟩

def extend (i : Y → X) (z : Y × (ι → qbar)) : X × (ι → ℂ) :=
  (i z.1, fun j => (z.2 j : ℂ))

variable {P : X × (ι → ℂ) → Prop} {Q : Y × (ι → qbar) → Prop}

theorem ex (h : Transfers (extend i) P Q) :
    Transfers i (fun x => ∃ z, P (x,z)) (fun y => ∃ a, Q (y,a)) := by
  refine ⟨SA.ex (p := fun x z => P (x,z)) h.1, fun y hy => ?_⟩
  have hs : SA ∅ (fun z => P (i y,z)) := h.1.comp ((SA.const hy).prod_mk SA.self)
  exact (sa_exists hs).trans (exists_congr fun a =>
    h.2 (y,a) (hy.prod_mk (sa_tuple_const a)))

theorem all (h : Transfers (extend i) P Q) :
    Transfers i (fun x => ∀ z, P (x,z)) (fun y => ∀ a, Q (y,a)) := by
  refine ⟨SA.all (p := fun x z => P (x,z)) h.1, fun y hy => ?_⟩
  have hs : SA ∅ (fun z => P (i y,z)) := h.1.comp ((SA.const hy).prod_mk SA.self)
  exact (sa_forall hs).trans (forall_congr' fun a =>
    h.2 (y,a) (hy.prod_mk (sa_tuple_const a)))

theorem closed {p q : Prop}
    (h : Transfers (id : Unit → Unit) (fun _ => p) (fun _ => q)) : p ↔ q :=
  h.2 () SA.self

#print axioms ex
#print axioms all
#print axioms closed
end Transfers
end Positive
