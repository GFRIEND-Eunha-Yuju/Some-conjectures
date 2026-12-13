import HamiltonAbsFlex
import HamiltonAbsAssign
import HamiltonAbsDecomp
import HamiltonAbsClose

namespace Q404

theorem finishAbs {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop}
    {K : Finset (α × α)} {x y : α} {S T : Finset α} {d : ℕ}
    (hc : Cover E K d) (hf : Flexible E K x y S) (ht : Chain E y x T)
    (hd : Disjoint (T \ {y,x}) S)
    (σ : Equiv.Perm {i // i ∉ S ∪ T}) (hσ : ∀ i : {i // i ∉ S ∪ T}, E i (σ i))
    (hd' : ∀ V : Finset {i // i ∉ S ∪ T}, (∀ i ∈ V, ∀ j ∈ V, σ.SameCycle i j → i=j) → V.card ≤ d) :
    ∃ ρ : Equiv.Perm α, (∀ i, E i (ρ i)) ∧ ∀ i j, ρ.SameCycle i j := by
  obtain ⟨P,hp,hch,hdis,hu⟩ := decompose_cycles σ hσ hd'
  obtain ⟨F,hF,hpair,hpath⟩ := assign_cover hc hp hch hdis hu
  have hs : Disjoint S (K.biUnion F) := by
    rw [hF,Finset.disjoint_left]
    intro i hi
    simp [hi]
  apply closeChain (hf.2.2 F hs hpair hpath) ht hf.2.1
  · rw [Finset.pair_comm x y, hF, Finset.disjoint_left]
    intro i hi
    have hit := (Finset.mem_sdiff.mp hi).1
    have his := Finset.disjoint_left.mp hd hi
    simp [hit,his]
  · rw [hF]
    ext i
    simp
    tauto

end Q404
