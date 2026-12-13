import HamiltonHall
import SheRobust

namespace Q404

theorem SheCut.hall {h k M J : ℕ} {E : Fin h → Fin h → Prop} {c L : ℝ}
    (hs : SheCut E (c*h/L)) (hd : MinDegree E (1/L))
    (hsym : ∀ x y, E x y ↔ E y x)
    (hc : 0 < c) (hc' : c ≤ 1) (hL : 1 ≤ L)
    (hsmall : ((k+M/J+2:ℕ):ℝ) < c*h/(8*L^2))
    (X Y : Finset (Fin h)) (he : X.card = Y.card) (ht : X.card ≤ k+M/J+1) :
    ∃ f : {x : Fin h // x ∉ X} ≃ {y : Fin h // y ∉ Y}, ∀ x, E x.val (f x).val := by
  have hL' : 0 < L := by linarith
  have hr : Robust E (c/(8*L^2)) (1/(4*L)) := by
    apply hs.robust (by positivity) (by positivity)
    rw [Fintype.card_fin]
    exact le_of_eq (by field_simp; ring)
  have hd' : MinDegree (Function.swap E) (1/L) := by
    have eq : Function.swap E = E := funext (fun i => funext (fun j => propext (hsym j i)))
    rw [eq]
    exact hd
  apply hr.matching hd hd' X Y he
  · rw [Fintype.card_fin]
    calc
      _ ≤ ((k+M/J+2:ℕ):ℝ) := by exact_mod_cast (show Y.card ≤ k+M/J+2 by omega)
      _ < _ := hsmall
      _ = _ := by ring
  · field_simp
    linarith

theorem reserveNeighbors {h k M J : ℕ} {c L : ℝ}
    (hc : c ≤ 1) (hL : 1 ≤ L)
    (hsmall : ((k+M/J+2:ℕ):ℝ) < c*h/(8*L^2))
    (n : ℕ) (hn : (h:ℝ)/L ≤ n) : k+M/J+2 ≤ n := by
  have hL' : 0 < L := by linarith
  have hm : c*h/(8*L^2) ≤ (h:ℝ)/L := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show c ≤ 8*L by linarith) (Nat.cast_nonneg (α := ℝ) h)]
  exact_mod_cast hsmall.le.trans (hm.trans hn)

end Q404

