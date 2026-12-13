import CompactFit
import ShiftFit
import SmoothFit
import CycleFit

namespace EES

private theorem reducePeriod (d : ℝ) (hd : 1 < d)
    (n m : ℕ) (hm : 0 < m) (h : d + 1 = (n : ℝ) / m) :
    ∃ p q : ℕ, 0 < q ∧ 2*q < p ∧ p.Coprime q ∧ d+1 = (p : ℝ)/q ∧ p ≤ n := by
  let g := n.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hm
  have h1 : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have h2 : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hq : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hg
  have ha : (↑(n / g) : ℝ) * g = n := by exact_mod_cast h1
  have hb : (↑(m / g) : ℝ) * g = m := by exact_mod_cast h2
  have he : (d+1) * (↑(m / g) : ℝ) = ↑(n / g) := by
    apply mul_right_cancel₀ (show (g : ℝ) ≠ 0 by positivity)
    rw [mul_assoc, hb, ha]
    exact (eq_div_iff (by positivity)).mp h
  refine ⟨n/g, m/g, hq, ?_, Nat.coprime_div_gcd_div_gcd hg, (eq_div_iff (by positivity)).mpr he, Nat.div_le_self _ _⟩
  have hh : (2 : ℝ) * ↑(m/g) < ↑(n/g) := by
    rw [← he]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  exact_mod_cast hh

theorem lower {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℝ)
    (hd : 1 < d) (hf : Fails G d) :
    ∃ p q : ℕ, 0 < q ∧ 2*q < p ∧ p.Coprime q ∧ d+1 = (p : ℝ)/q ∧ p+2 ≤ Fintype.card V := by
  classical
  obtain ⟨x,hx,he⟩ := compactFit G d hd hf
  have hsize := shiftFit G d hd hf x hx he
  let S := Finset.univ.image x
  have ha : ¬ ∃ r : ℝ → ℕ, ∀ u ∈ S, ∀ v ∈ S, v-u = 1 ∨ v-u = -d → r u < r v := by
    rintro ⟨r,hr⟩
    exact smoothFit G d hd hf x he (fun u => r (x u))
      (fun u v _ h => hr _ (Finset.mem_image_of_mem x (Finset.mem_univ u))
        _ (Finset.mem_image_of_mem x (Finset.mem_univ v)) h)
  obtain ⟨n,m,hm,h,hn⟩ := cycleFit S d hd ha
  obtain ⟨p,q,hq,hp,hcop,heq,hpn⟩ := reducePeriod d hd n m hm h
  exact ⟨p,q,hq,hp,hcop,heq,le_trans (Nat.add_le_add_right (hpn.trans hn) 2) hsize⟩

end EES
