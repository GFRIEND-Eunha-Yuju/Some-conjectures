import Defects
import Arith
import Diff
import Graph
import Necessity
import Suffix

namespace Israel

theorem classification (n : ℕ) (hn : 0 < n) (ht : ¬10 ∣ n) :
    Set.Infinite {m | Solution n m} ↔ Good n := by
  refine ⟨necessary n hn ht, ?_⟩
  intro hg
  obtain ⟨hbig, hcase⟩ := good_cases n hn ht hg
  have inv := graph_inv n hbig F F_zero F_step
  let π := QuotientAddGroup.mk' (defects n inv)
  have vanish : ∀ x, π (F x) = 0 := by
    apply diff_zero (fun i => π (F i)) n hcase hg.1
    · simp [F_zero]
    · intro y j hj
      rw [F_step y j hj, map_add]
    · exact quotient_step n hbig inv
  apply suff n hn ht hg
  intro a b c
  have h : π (F a - F b - F c) = 0 := by
    rw [map_sub,map_sub,vanish,vanish,vanish,sub_zero,sub_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp h

theorem conjecture (t : ℕ) (ho : Odd t) :
    Set.Infinite {m | Solution (2^t) m} := by
  have ht : ¬10 ∣ 2^t := by
    intro h
    have h5 := dvd_trans (show 5 ∣ 10 by decide) h
    have hp : Nat.Prime 5 := by decide
    exact (by decide : ¬5 ∣ 2) (hp.dvd_of_dvd_pow h5)
  apply (classification _ (by positivity) ht).mpr
  obtain ⟨j,rfl⟩ := ho
  exact good_pow j

#print axioms classification
#print axioms conjecture

end Israel
