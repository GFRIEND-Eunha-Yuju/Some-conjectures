import HamiltonAbsBase
import HamiltonAbsZigDef
namespace Q404
variable {α : Type} [DecidableEq α] {E : α → α → Prop}
private theorem oneCh (E : α → α → Prop) (x : α) : Chain E x x {x} :=
  ⟨[x], by simp⟩

private theorem endsZ {x y : α} {S : Finset α} (h : Zig E x y S) : x ∈ S ∧ y ∈ S := by
  cases h <;> simp

local macro "sets404" : tactic => `(tactic| (simp only [Finset.disjoint_left, Finset.mem_union,
  Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at *; grind))

set_option maxHeartbeats 1800000 in
theorem buildZ (glue : ∀ {i j z : α} {U V : Finset α}, Chain E i j U → Chain E j z V → Disjoint (U \ {j}) V → Chain E i z (U ∪ V)) {x y : α} {S : Finset α} (h : Zig E x y S)
    (B : Finset α) (k : ℕ)
    (avoid : Disjoint (S \ {x,y}) B)
    (route : ∀ a b : α, a ≠ b → ∀ F : Finset α, F.card ≤ B.card + S.card * (k+2) →
      ∃ R, Chain E a b R ∧ R.card ≤ k+2 ∧ Disjoint (R \ {a,b}) F) :
    ∃ t W, Gadget E x y t W ∧ y ∈ W ∧ W.card ≤ S.card * (k+2) ∧ Disjoint (W \ {x,y}) B := by
  induction h generalizing B with
  | @edge x y ne e =>
    refine ⟨y,{x,y},⟨?_,?_⟩,by simp,?_,avoid⟩
    · simpa using (oneCh E x).append (oneCh E y) (by simp [ne]) e
    · intro a b T hT ex ey hd
      have g := ((oneCh E x).append hT (by sets404) ex).append (oneCh E y) (by sets404) ey
      convert g using 1
      ext
      simp
      all_goals tauto
    · exact Nat.le_mul_of_pos_right _ (by omega)
  | @step x y r b u v S hz ex eu ey ev nd ds ih =>
    simp at nd
    obtain ⟨hu,hv⟩ := endsZ hz
    have hc : ({x,y,r,b} ∪ S : Finset α).card * (k+2) = S.card * (k+2) + 4*(k+2) := by
      rw [Finset.card_union_of_disjoint ds]
      simp [nd,add_mul,add_comm]
    rw [hc] at route ⊢
    have c1 : (B ∪ {x,y,r,b}).card ≤ B.card + 4 := by
      have := Finset.card_union_le B {x,y,r,b}
      simpa [nd] using this
    obtain ⟨t,W,g,hw,cw,dw⟩ := ih (B ∪ {x,y,r,b}) (by sets404) (fun a z ha F hf => route a z ha F (by omega))
    have hwu := g.1.left
    have c2 : (B ∪ W ∪ {x,y}).card ≤ B.card + W.card + 2 := by
      have := Finset.card_union_le (B ∪ W) {x,y}
      rw [show ({x,y} : Finset α).card = 2 by simp [nd]] at this
      have := Finset.card_union_le B W
      omega
    obtain ⟨R,hr,cr,dr⟩ := route r b (by grind) (B ∪ W ∪ {x,y}) (by omega)
    have c3 : (B ∪ W ∪ R ∪ {x}).card ≤ B.card + W.card + R.card + 1 := by
      have := Finset.card_union_le (B ∪ W ∪ R) {x}
      simp only [Finset.card_singleton] at this
      have := Finset.card_union_le B W
      have := Finset.card_union_le (B ∪ W) R
      omega
    obtain ⟨C,hc',cc,dc⟩ := route y u (by sets404) (B ∪ W ∪ R ∪ {x}) (by omega)
    have WR : Disjoint W R := by sets404
    have CX := hc'.left
    have cy : Disjoint (C \ {u}) (W ∪ R) := by sets404
    have out : Disjoint (({x} ∪ R ∪ (C ∪ W)) \ {x,y}) B := by sets404
    refine ⟨t,{x} ∪ R ∪ (C ∪ W),⟨?_,?_⟩,by simp [CX],?_,out⟩
    · have G := glue hc' g.1 (by sets404)
      exact ((oneCh E x).append hr (by sets404) ex).append G (by sets404) ey
    · intro a z T hT ha he hd
      have G := glue hc' (g.2 r b R hr eu ev WR) cy
      have X := ((oneCh E x).append hT (by sets404) ha).append G (by sets404) he
      convert X using 1
      ext
      simp
      all_goals tauto
    · have := Finset.card_union_le ({x} ∪ R) (C ∪ W)
      have := Finset.card_union_le C W
      have := Finset.card_union_le {x} R
      simp only [Finset.card_singleton] at this
      omega
end Q404


