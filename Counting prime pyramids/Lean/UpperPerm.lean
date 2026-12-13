import Base404
import UpperBregman

namespace Guy

def opts {n : ℕ} (i j : Fin n) : ℕ :=
  if j.val = 0 ∨ Nat.Prime (i.val+j.val+2) then 1 else 0

variable {n : ℕ} [NeZero n]

def nextPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.symm.trans ((Equiv.addRight (1 : Fin n)).trans σ)

lemma next_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nextPerm σ (σ i) = σ (i+1) := by simp [nextPerm]

lemma next_val (i : Fin n) : (i+1).val = (i.val+1) % n := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private lemma adm_of {I : Type} [Fintype I] [DecidableEq I] (M : I → I → ℕ) (f : I ≃ I)
    (hf : ∀ i, M i (f i) = 1) : f ∈ Bregman.adm M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩

lemma next_adm {σ : Equiv.Perm (Fin n)} (hσ : Row σ) :
    nextPerm σ ∈ Bregman.adm (@opts n) := by
  classical
  apply adm_of
  intro i
  obtain ⟨k,rfl⟩ := σ.surjective i
  rw [next_apply, opts]
  split_ifs with hgood
  · rfl
  exfalso
  apply hgood
  by_cases h : k.val+1 = n
  · left
    apply hσ.1
    rw [next_val, h,Nat.mod_self]
  · right
    apply hσ.2.2
    rw [next_val,Nat.mod_eq_of_lt (by omega)]

theorem count_le_adm (n : ℕ) [NeZero n] : A n ≤ (Bregman.adm (@opts n)).card := by
  classical
  rw [A, ← Fintype.card_coe]
  apply Fintype.card_le_of_injective
    (fun s : {σ : Equiv.Perm (Fin n) // Row σ} =>
     (⟨nextPerm s.1, next_adm s.2⟩ : ↥(Bregman.adm (@opts n))))
  intro s u he
  have e : nextPerm s.val = nextPerm u.val := congrArg Subtype.val he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  suffices ∀ k (hk : k < n), s.val ⟨k,hk⟩ = u.val ⟨k,hk⟩ from this i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    exact Fin.ext ((s.property.1 _ rfl).trans (u.property.1 _ rfl).symm)
  | succ k ih =>
    intro hk
    let j : Fin n := ⟨k, by omega⟩
    have r : (⟨k+1,hk⟩ : Fin n) = j+1 :=
      Fin.ext (by rw [next_val, Nat.mod_eq_of_lt hk])
    have hj : s.val j = u.val j := ih _
    rw [r, ← next_apply, ← next_apply, hj,e]

end Guy


