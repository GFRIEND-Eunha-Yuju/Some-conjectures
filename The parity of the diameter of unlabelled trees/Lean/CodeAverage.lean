import CodeTotal
import WalshObservables

open Finset
namespace Walsh.Code

variable {β : Type*}

def mapB (F : ∀ h, Sym2 (layer h).α → β)
    (t : Σ h, Sym2 (layer h).α) : β := F t.1 t.2

def mapC (zero : β) (G : ∀ h, Multiset (layer h).α → β) :
    (Σ h, CentralType h) → β
  | ⟨0,_⟩ => zero
  | ⟨h+1,t⟩ => G h t

theorem aggregateB (F : ∀ h, Sym2 (layer h).α → β) (f : β → ℝ) (n : ℕ) :
    (∑ t ∈ bicentralTrees n, f (mapB F t)) = sumB (fun h p => f (F h p)) n := by
  rw [bicentralTrees, sum_sigma]
  rfl

theorem aggregateC (zero : β) (G : ∀ h, Multiset (layer h).α → β) (f : β → ℝ)
    (n : ℕ) (hn : 2 ≤ n) :
    (∑ t ∈ centralTrees n, f (mapC zero G t)) = sumC (fun h p => f (G h p)) n := by
  rw [centralTrees, sum_sigma, sumC]
  apply sum_congr rfl
  intro h _
  cases h with
  | zero =>
    have he : centralLevel n 0 = ∅ := by
      apply card_eq_zero.mp
      have he := centralLevel_card n 0
      rw [cHeight,rHeight,rLe_base,ite_eq_right (by omega)] at he
      exact_mod_cast he
    rw [he, sum_empty, CF]
  | succ h => rfl

end Walsh.Code
