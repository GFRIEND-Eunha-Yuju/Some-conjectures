import CyclesTrace


namespace Q404
open Finset
open scoped Classical
noncomputable section

abbrev ShortWalk (ι : Type) (J : ℕ) := Σ n : Fin J, Fin (n.val+1) → ι
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J k : ℕ}

def walkSupport (w : ShortWalk ι J) : Finset ι := univ.image w.2

def Follows (σ : Equiv.Perm ι) (w : ShortWalk ι J) : Prop :=
  Function.Injective w.2 ∧
  (∀ i : Fin w.1.val, σ (w.2 i.castSucc) = w.2 i.succ) ∧
  σ (w.2 (Fin.last w.1.val)) = w.2 0

def ShortPacked (σ : Equiv.Perm ι) (J k : ℕ) : Prop :=
  ∃ t : Finset (ShortWalk ι J), k ≤ t.card ∧ (∀ w ∈ t, Follows σ w) ∧
    (t : Set (ShortWalk ι J)).PairwiseDisjoint walkSupport

end
end Q404
