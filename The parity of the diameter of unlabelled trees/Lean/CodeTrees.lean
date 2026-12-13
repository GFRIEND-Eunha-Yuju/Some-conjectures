import CodeForest
import CodeEuler
import CodePairs
import CodeCentre

namespace Walsh.Code
open Finset
open scoped Classical
noncomputable section

/-- Codes with height at most h are iterated multisets. The smaller alphabet
    records those of height strictly less than h, in the same ambient type. -/
structure Layer where
  α : Type
  w : α → ℕ
  pos : ∀ x, 0 < w x
  full : ℕ → Finset α
  low : ℕ → Finset α
  P : α → Prop
  mem : ∀ n x, x ∈ full n ↔ w x = n
  memLow : ∀ n x, x ∈ low n ↔ w x = n ∧ P x

def root {α : Type} (A : ℕ → Finset α) : ℕ → Finset (Multiset α)
  | 0 => ∅
  | n+1 => forest A n

theorem root_mem {α : Type} (w : α → ℕ) (A : ℕ → Finset α) (P : α → Prop)
    (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n ∧ P a)
    (n : ℕ) (s : Multiset α) :
    s ∈ root A n ↔ (s.map w).sum + 1 = n ∧ ∀ a ∈ s, P a := by
  cases n with
  | zero => simp [root]
  | succ n => simp only [root, mem_forest w A P pos ha, Nat.succ.injEq]

def layer : ℕ → Layer
  | 0 => {
    α := Unit
    w := fun _ => 1
    pos := by simp
    full := fun n => if 1 = n then {()} else ∅
    low := fun _ => ∅
    P := fun _ => False
    mem := by intro n x; cases x; split <;> simp_all
    memLow := by simp }
  | h+1 =>
    let L := layer h
    { α := Multiset L.α
      w := fun s => (s.map L.w).sum + 1
      pos := by intro s; omega
      full := root L.full
      low := root L.low
      P := fun s => ∀ a ∈ s, L.P a
      mem := by
        intro n s
        simpa using root_mem L.w L.full (fun _ => True) L.pos (by simpa using L.mem) n s
      memLow := root_mem L.w L.low L.P L.pos L.memLow }

theorem root_card {α : Type} (w : α → ℕ) (A : ℕ → Finset α) (P : α → Prop)
    (pos : ∀ a, 0 < w a) (ha : ∀ n a, a ∈ A n ↔ w a = n ∧ P a) (h : ℕ)
    (ca : ∀ n, ((A n).card : ℝ) = rLe n h) (n : ℕ) :
    ((root A n).card : ℝ) = rLe n (h+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [root]
    | 1 => simp [root,forest]
    | n+2 =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
      rw [rLe_rec, root, eulerP w A _ P pos ha (mem_forest w A P pos ha)]
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range.mp hk
      rw [← ih (n+1-k) (by omega), show n+1-k = n+1-1-k+1 by omega, root]
      simp only [ca]

theorem full_card (h n : ℕ) : (((layer h).full n).card : ℝ) = rLe n h := by
  induction h generalizing n with
  | zero => rw [rLe_base]; by_cases hn : n = 1 <;> simp [layer,hn,eq_comm]
  | succ h ih =>
    exact root_card (layer h).w (layer h).full (fun _ => True) (layer h).pos
      (by simpa using (layer h).mem) h ih n

theorem low_card (h n : ℕ) : (((layer (h+1)).low n).card : ℝ) = rLe n h := by
  induction h generalizing n with
  | zero =>
    rw [rLe_base]
    match n with
    | 0 => simp [layer,root]
    | 1 => simp [layer,root,forest]
    | n+2 => simp [layer, root, forest]; ext; simp
  | succ h ih =>
    exact root_card (layer (h+1)).w (layer (h+1)).low (layer (h+1)).P
      (layer (h+1)).pos (layer (h+1)).memLow h ih n

def exactHeight (h n : ℕ) : Finset (layer h).α := (layer h).full n \ (layer h).low n

theorem exact_mem (h n : ℕ) (x : (layer h).α) :
    x ∈ exactHeight h n ↔ (layer h).w x = n ∧ ¬(layer h).P x := by
  rw [exactHeight, mem_sdiff, (layer h).mem, (layer h).memLow]
  tauto

theorem exact_card (h n : ℕ) : ((exactHeight h n).card : ℝ) = rHeight n h := by
  have sub : (layer h).low n ⊆ (layer h).full n := fun x hx =>
    ((layer h).mem n x).mpr (((layer h).memLow n x).mp hx).1
  rw [exactHeight, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),full_card]
  cases h with
  | zero => simp [layer,rHeight]
  | succ h => rw [low_card,rHeight]

def bicentric (h n : ℕ) := pairs (exactHeight h) n

theorem bicentric_card (h n : ℕ) : ((bicentric h n).card : ℝ) = bHeight n h := by
  apply pairs_card _ _ _ (exact_card h)
  intro i j hne
  rw [disjoint_left]
  intro x hi hj
  exact hne (((exact_mem h i x).mp hi).1.symm.trans ((exact_mem h j x).mp hj).1)

def centric (h n : ℕ) := central (exactHeight h)
  (root (layer h).full) (root (layer h).low) n

theorem centric_card (h n : ℕ) : ((centric h n).card : ℝ) = cHeight n (h+1) := by
  let L := layer h
  have hu (n : ℕ) (s : Multiset L.α) : s ∈ root L.full n ↔ (s.map L.w).sum + 1 = n := by
    simpa using root_mem L.w L.full (fun _ => True) L.pos (by simpa using L.mem) n s
  have hv := root_mem L.w L.low L.P L.pos L.memLow
  refine central_card _ _ _ h (full_card (h+1)) (low_card h) (exact_card h) ?_ ?_ ?_ ?_ n
  · exact fun i s hs => (hu i s).mpr ((hv i s).mp hs).1
  · intro i j x s hx hs
    apply (hu _ _).mpr
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hi : L.w x = i := ((exact_mem h i x).mp hx).1
    have hj := ((hv j s).mp hs).1
    omega
  · intro i j x s hx hs hxs
    exact ((exact_mem h i x).mp hx).2 (((hv j s).mp hs).2 x hxs)
  · intro i j s hi hj
    exact ((hv i s).mp hi).1.symm.trans ((hv j s).mp hj).1

end
end Walsh.Code
