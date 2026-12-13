import HamiltonBase
namespace Q404

inductive Zig {α : Type} [DecidableEq α] (E : α → α → Prop) : α → α → Finset α → Prop
  | edge {x y} : x ≠ y → E x y → Zig E x y {x,y}
  | step {x y r b x' y' S} : Zig E x' y' S → E x r → E x' r → E b y → E b y' →
    [x,y,r,b].Nodup → Disjoint {x,y,r,b} S → Zig E x y ({x,y,r,b} ∪ S)

end Q404
