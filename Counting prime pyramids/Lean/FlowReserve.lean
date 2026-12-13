import FlowReserveDegree
import FlowReserveNumerics
import FlowNeighbors
import FlowHall
import JoinAttach

namespace Q404
open Filter Real

theorem reserve_ready (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      let h := reserve N
      let M := bulk N
      let k := ⌊log N ^ 12⌋₊
      let J := ⌊log N ^ 9⌋₊
      (SheCut (fun i j : Fin h => primeEdge i.val j.val) (c*h/log N) →
       ∀ L R : Finset (Fin h), L.card = R.card → L.card ≤ k+M/J+1 →
        ∃ f : {x : Fin h // x ∉ L} ≃ {y : Fin h // y ∉ R},
          ∀ x, primeEdge x.val.val (f x).val.val) ∧
      (∀ v : ℕ, 2*h ≤ v → v < N → ∀ b : ℕ, b < 2 → v % 2 + b = 1 →
        k+M/J+2 ≤ (Finset.univ.filter (fun i : Fin h => Nat.Prime (v+2*i.val+b+2))).card) := by
  filter_upwards [reserve_numerics c hc, tendsto_reserve.eventually reserve_minDegree,
    tendsto_reserve.eventually (eventually_ge_atTop 1), flowNeighbors] with N hnum hd hpos hn
  obtain ⟨hL, hlo, hhi, hsm⟩ := hnum
  have hp : 1 < 2 * (reserve N : ℝ) := by exact_mod_cast (by omega : 1 < 2 * reserve N)
  have hle : 1/log N ≤ 1/log (2*(reserve N:ℝ)) :=
    one_div_le_one_div_of_le (Real.log_pos hp)
      (Real.log_le_log (by linarith) (by exact_mod_cast hhi))
  constructor
  · intro hs
    apply hs.hall _ _ hc hc' hL hsm
    · intro i
      exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (hd i)
    · intro i j
      unfold primeEdge
      rw [add_comm (2 * i.val) (2 * j.val)]
  · intro v hv hv' b hb hb'
    exact reserveNeighbors hc' hL hsm _ (hn (reserve N) v hlo (by omega) hv hv' b hb hb')
end Q404
