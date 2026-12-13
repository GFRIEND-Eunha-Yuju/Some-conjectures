import FlowReserve
import HamiltonParameters
import HamiltonAssemble
import Join
import Constraints
import UpperBulk
namespace Q404
open Filter Real Finset PrimeRows
open scoped Classical
def ReserveCuts (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, SheCut (fun i j : Fin n => primeEdge i.val j.val) (c*n/log n)

theorem prime_ham (ha : AbsStatement) (c : ℝ) (hc : 0<c) (hc' : c ≤ 1)
    (hr : ReserveCuts c) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin n),
      (∀ i, primeEdge i.val (p (σ i)).val) ∧ ∀ i j, σ.SameCycle i j := by
  unfold ReserveCuts at hr
  filter_upwards [hr,reserve_minDegree,hamilton_parameters c hc hc',
    eventually_ge_atTop 2] with n hcut hdeg hnum hn
  intro p
  obtain ⟨a,b,e,f,g,h,i,j,k,l⟩ := hnum
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log n := log_pos (by linarith)
  have hd : MinDegree (fun i j : Fin n => primeEdge i.val j.val) (1/(2*log n)) := by
    intro u
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hdeg u)
    apply one_div_le_one_div_of_le (log_pos (by linarith))
    rw [log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) hn']
  have ho := hcut.robust (by positivity) a.le (by simpa only [Fintype.card_fin] using l)
  refine hamilton_contract_of longFactorProof ha _ p _ _ _ _ a b e f g h i j k ho ?_ hd ?_
  · exact hcut.flip.robust (by positivity) a.le (by simpa only [Fintype.card_fin] using l)
  · have he : flip (fun i j : Fin n => primeEdge i.val j.val) = (fun i j : Fin n => primeEdge i.val j.val) := by
      funext i j; change primeEdge j.val i.val = primeEdge i.val j.val; unfold primeEdge; rw [add_comm (2*_) (2*_)]
    rw [he]; exact hd

theorem join_ready (ha : AbsStatement) (c : ℝ) (hc : 0<c) (hc' : c ≤ 1)
    (hr : ReserveCuts c) : ∀ᶠ n in atTop, CanJoin n := by
  have hp := prime_ham ha c hc hc' hr
  unfold ReserveCuts at hr
  obtain ⟨_,_,herr⟩ := weights_error 1 (by norm_num)
  filter_upwards [reserve_ready c hc hc',tendsto_reserve.eventually hp,
    tendsto_reserve.eventually hr,herr,tendsto_reserve.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with n hw hham hcut he hr1 hn
  obtain ⟨hJ,hh,hm,_,_⟩ := he
  have hm' : 0 < bulk n := hm
  have hsmall : reserve n ≤ n/2 := by unfold bulk at hm'; omega
  have hlog := log_pos (show (1:ℝ) < reserve n by exact_mod_cast hr1)
  have hcN : SheCut (fun i j : Fin (reserve n) => primeEdge i.val j.val)
      (c*reserve n/log n) := by
    intro X Y hxy
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hcut X Y hxy)
    exact div_le_div_of_nonneg_left (by positivity) hlog
      (Real.log_le_log (by positivity) (by exact_mod_cast (show reserve n ≤ n by omega)))
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (reserve n) := ⟨by omega⟩
  have valid (i j : Fin (bulk n)) (h : kernel n i j = 1) :
      primeEdge (reserve n+i.val) (reserve n+j.val) := by
    unfold kernel adj at h
    split at h
    · assumption
    · simp at h
  intro G hg
  apply join_bound hJ hm' (by unfold bulk; omega) (by unfold bulk; omega)
    (hw.1 hcN) hham hw.2 G
  intro p h
  obtain ⟨hu,hv,hs⟩ := hg p h
  exact ⟨fun i => valid _ _ (hu i),fun i => valid _ _ (hv i),hs⟩

theorem asymptotic_of_cuts (ha : AbsStatement)
    (c b : ℝ) (hc : 0<c) (hc' : c ≤ 1) (hb : 0<b) (hb' : b<1/4)
    (hr : ReserveCuts c) (hx : ∀ᶠ n in atTop, Cuts n b) :
    Expansion Guy.A ∧ ∀ᶠ n in atTop, 0 < Guy.A n := by
  obtain ⟨K,hK,hw⟩ := avg_uniform b hb
  exact from_constraints b K hb hb' hK Guy.D_sharp bulk_expansion avg_expansion
    avg_large avg_le hw hx (join_ready ha c hc hc' hr)
end Q404

