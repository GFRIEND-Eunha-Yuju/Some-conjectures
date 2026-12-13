import SheBound
import SheRobust
import JoinAttach
import Degree

open Filter Real Finset
namespace Q404

private theorem reserve_eq (n : ℕ) (i : Fin n) :
    (∑ j, suffix n 0 i j) = (Guy.deg (⟨2*i.val+1, by omega⟩ : Fin (2*n)) : ℝ) := by
  simp only [suffix, Nat.zero_add, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Guy.deg]
  congr 1
  apply card_bij (fun j _ => (⟨2*j.val, by omega⟩ : Fin (2*n)))
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change Nat.Prime (2*i.val+1+2*j.val+2)
    rw [show 2*i.val+1+2*j.val+2 = 2*i.val+2*j.val+3 by omega]
    exact (mem_filter.mp hj).2
  · intro a _ b _ h
    simp only [Fin.mk.injEq] at h
    omega
  · intro j hj
    have hp : Nat.Prime (2*i.val+1+j.val+2) := (mem_filter.mp hj).2
    have he : 2*(j.val/2) = j.val := by rcases hp.eq_two_or_odd with u | u <;> omega
    refine ⟨⟨j.val/2,by omega⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext he⟩
    change Nat.Prime (2*i.val+2*(j.val/2)+3)
    rw [show 2*i.val+2*(j.val/2)+3 = 2*i.val+1+j.val+2 by omega]
    exact hp

theorem cuts_reserve_of (hs : ∀ᶠ n : ℕ in atTop, SuffixBound n) :
    ∀ᶠ n : ℕ in atTop, SheCut (fun i j : Fin n => primeEdge i.val j.val) ((1/100:ℝ)*n/log n) := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (Guy.uniform_deg (1/20) (by norm_num))
  filter_upwards [hs,eventually_ge_atTop N,eventually_ge_atTop 2] with n hs hN h2
  have h2' : 2 ≤ (n:ℝ) := by exact_mod_cast h2
  have hn' : 0 < log (n:ℝ) := log_pos (by linarith)
  have hnn : 0 < log (2*n:ℕ) := log_pos (by exact_mod_cast (show 1 < 2*n by omega))
  have hd : ∀ i, |(∑ j, suffix n 0 i j)-(2*n:ℕ)/log (2*n:ℕ)| ≤
      (2*n:ℕ)/(20*log (2*n:ℕ)) := by
    intro i
    rw [reserve_eq, div_mul_eq_div_div_swap]
    convert hn (2*n) (by omega) ⟨2*i.val+1,by omega⟩ using 1
    ring
  intro X Y hxy
  rw [Fintype.card_fin] at hxy
  have cut := hs 0 (by omega) (by simp only [Nat.cast_zero,mul_zero]; positivity) _ hd X Y hxy
  have hlog : log (2*n:ℕ) ≤ 2*log (n:ℝ) := by
    push_cast
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num : (0:ℝ)<2) h2']
  have hh : (1/100:ℝ)*n/log n ≤ (2*n:ℕ)/(40*log (2*n:ℕ)) := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    have hnn' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    have he : ((2*n:ℕ):ℝ) = 2*(n:ℝ) := by push_cast; rfl
    rw [he] at hnn' ⊢
    nlinarith [mul_pos (show 0 < (n:ℝ) by linarith) hn']
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans (cut.trans ?_)
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [suffix,Nat.zero_add,primeEdge]; congr)
end Q404

