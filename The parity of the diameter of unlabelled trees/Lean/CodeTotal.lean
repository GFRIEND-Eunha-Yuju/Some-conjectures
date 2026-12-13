import CodeTrees
open Finset
namespace Walsh.Code
noncomputable section

def CentralType : ℕ → Type
  | 0 => (layer 0).α
  | h+1 => Multiset (layer h).α

def centralLevel (n : ℕ) : (h : ℕ) → Finset (CentralType h)
  | 0 => exactHeight 0 n
  | h+1 => centric h n

theorem centralLevel_card (n h : ℕ) :
    ((centralLevel n h).card : ℝ) = cHeight n h := by
  cases h with
  | zero => exact exact_card 0 n
  | succ h => exact centric_card h n

/-- Unlabelled trees with a central vertex. The height-zero code is the singleton. -/
def centralTrees (n : ℕ) := (range (n+1)).sigma (centralLevel n)

/-- Unlabelled trees with a central edge, split into an unordered pair at the edge. -/
def bicentralTrees (n : ℕ) :=
  (range (n+1)).sigma (fun h => bicentric h n)

theorem centralTrees_card (n : ℕ) : ((centralTrees n).card : ℝ) = c n := by
  simp only [centralTrees, card_sigma, Nat.cast_sum, centralLevel_card, c]

theorem bicentralTrees_card (n : ℕ) : ((bicentralTrees n).card : ℝ) = b n := by
  simp only [bicentralTrees, card_sigma, Nat.cast_sum, bicentric_card, b]

end
end Walsh.Code
