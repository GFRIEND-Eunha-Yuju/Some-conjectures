import UpperCutSize
import SheBound
import Constraints

open Filter Real
namespace Q404

theorem suffix_adj (N : ℕ) (i j : Fin (bulk N)) :
    suffix (N/2) (reserve N) i j = (adj N i j:ℝ) := by
  unfold suffix adj
  split <;> simp

theorem cuts_bulk (h : ∀ᶠ n in atTop, SuffixBound n) :
    ∀ᶠ N in atTop, Cuts N (1/100) := by
  have ht : Tendsto (fun N : ℕ => N/2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with N hN

    omega
  filter_upwards [ht.eventually h,cut_size] with N hb hd
  obtain ⟨hr,hs,hrow,havg⟩ := hd
  intro X Y hxy
  have hu := hb (reserve N) hr hs ((N:ℝ)/Real.log N) (by
    intro i
    simpa only [suffix,adj,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using! hrow i) X Y hxy
  apply le_trans (mul_le_mul_of_nonneg_right havg (Nat.cast_nonneg _))
  simpa only [suffix,kernel,adj,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using! hu

#print axioms Q404.cuts_bulk
end Q404



