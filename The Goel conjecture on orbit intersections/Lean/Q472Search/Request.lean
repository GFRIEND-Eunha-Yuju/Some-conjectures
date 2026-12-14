import Q472Search.Violation
import Q472Jac.Contradiction
import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer
import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerBound

noncomputable section

namespace Q472Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

def Valid (M : ManySortedModel Context) : Prop :=
  (∀ i, ¬ ∀ n, M.test Bad i n) ∧
  (∀ i a b, a ≤ b → M.test Bad i b → M.test Bad i a)

def valid : Event Valid := by
  event_upwards [realization, basic Context, nf fieldSort,
    Transfer.transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context fieldSort]
    with M hr hb hn hj
  letI : M.Basic := hb
  letI : M.NumberFieldTheory fieldSort := hn
  refine ⟨?_, directed M hr⟩
  intro i h
  obtain ⟨xs, hd, hs, hnon, hf⟩ := hr i 0 (h 0)
  obtain ⟨hu, hdisc, hhit⟩ := unlimited_minor M fieldSort xs
    (xs.map (M.height (K := fieldSort))).sum
    (fun n => (hf n).mp (h n))
  exact Q472Jac.contradiction M fieldSort hj.1 ⟨i.2, hd⟩ xs hs hnon
    (xs.map (M.height (K := fieldSort))).sum rfl hu hdisc hhit

def request : Request (fun _ : ℕ × ℕ => True) Bad where
  U := Valid
  evt := valid
  ready := by
    intro i _
    refine ⟨Set.univ, ?_, ?_⟩
    · intro M hM h
      exact hM.1 i (fun n => h n (Set.mem_univ _))
    · intro a _ b _
      refine ⟨max a b, Set.mem_univ _, ?_⟩
      intro M hM h
      exact ⟨hM.2 i _ _ (le_max_left a b) h, hM.2 i _ _ (le_max_right a b) h⟩

end Q472Search
