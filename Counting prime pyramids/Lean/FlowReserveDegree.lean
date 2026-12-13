import Degree
import HamiltonBase

open Filter Finset
namespace Q404

private theorem reserve_card (h : ℕ) (i : Fin h) :
    Guy.deg (⟨2*i.val+1, by omega⟩ : Fin (2*h)) ≤
    (univ.filter fun j : Fin h => Nat.Prime (2*i.val+2*j.val+3)).card := by
  let f : Fin (2*h) → Fin h := fun j => ⟨j.val / 2, by omega⟩
  have parity (j : Fin (2*h)) (hp : Nat.Prime (2*i.val+1+j.val+2)) :
      j.val = 2*(j.val/2) := by
    rcases hp.eq_two_or_odd with he | ho
    · omega
    · omega
  unfold Guy.deg
  apply card_le_card_of_injOn f
  · intro j hj
    have hp : Nat.Prime (2*i.val+1+j.val+2) := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change Nat.Prime (2*i.val+2*(j.val/2)+3)
    rw [show 2*i.val+2*(j.val/2)+3 = 2*i.val+1+j.val+2 by
      have := parity j hp
      omega]
    exact hp
  · intro j hj k hk he
    have hj' := parity j (mem_filter.mp hj).2
    have hk' := parity k (mem_filter.mp hk).2
    have he' : j.val / 2 = k.val / 2 := congrArg Fin.val he
    exact Fin.ext (by omega)

theorem reserve_minDegree :
    ∀ᶠ h : ℕ in atTop, MinDegree
      (fun i j : Fin h => Nat.Prime (2*i.val+2*j.val+3)) (1/Real.log (2*h)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Guy.uniform_deg (1/2) (by norm_num))
  filter_upwards [eventually_ge_atTop N] with h hh
  intro i
  rw [Fintype.card_fin]
  have hd := (abs_le.mp (hN (2*h) (by omega) ⟨2*i.val+1, by omega⟩)).1
  push_cast at hd
  have hcard := reserve_card h i
  have hreal : 1 / Real.log (2*h) * ↑h ≤
      (Guy.deg (⟨2*i.val+1, by omega⟩ : Fin (2*h)) : ℝ) := by
    simp only [div_eq_mul_inv] at hd ⊢
    linarith
  apply hreal.trans
  apply Nat.cast_le.mpr
  convert hcard using 2
  ext j
  simp

end Q404
