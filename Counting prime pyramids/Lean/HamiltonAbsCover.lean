import HamiltonAbsCoverBase
import HamiltonAbsCoverGreedy
namespace Q404
open scoped Classical
open Finset Real
variable {α : Type} [Fintype α] [DecidableEq α]

private noncomputable def debt (E : α → α → Prop) (K : Finset (α × α)) (p : α × α) : ℝ :=
  exp (-((K.filter fun q => E q.1 p.1 ∧ E p.2 q.2).card : ℝ))

private theorem debt_step (E : α → α → Prop) (K : Finset (α × α)) (q p : α × α)
    (h : q ∉ K) :
    debt E (insert q K) p ≤ debt E K p - (if E q.1 p.1 ∧ E p.2 q.2 then debt E K p else 0) / 2 := by
  unfold debt
  rw [filter_insert]
  split_ifs with hp
  · rw [card_insert_of_notMem (by simp [h]), Nat.cast_add, Nat.cast_one, neg_add, exp_add]
    have h1 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-((K.filter fun q => E q.1 p.1 ∧ E p.2 q.2).card : ℝ))).le]
  · simp

theorem findCover (E : α → α → Prop) (γ : ℝ) (ho : MinDegree E γ) (hi : MinDegree (flip E) γ)
    (hg : 0 < γ) (m d : ℕ) (hm : 8 * ((d:ℝ) + 2 * Real.log (Fintype.card α)) ≤ γ^2 * m)
    (hb : 2 * (2 * (m:ℝ) + 1) ≤ γ * Fintype.card α) :
    ∃ K : Finset (α × α), K.card ≤ m ∧ Cover E K d := by
  have hn : 0 < (Fintype.card α : ℝ) := pos_of_mul_pos_right (by linarith [(Nat.cast_nonneg (α := ℝ) m)] : 0 < γ * Fintype.card α) hg.le
  have aux (k : ℕ) (hk : k ≤ m) : ∃ K : Finset (α × α), K.card ≤ k ∧ Cover E K 0 ∧
      (∑ p, debt E K p) ≤ (Fintype.card α : ℝ)^2 * exp (-(γ^2 / 8) * k) := by
    induction k with
    | zero =>
      refine ⟨∅, le_rfl, ⟨by simp, by simp, by simp⟩, ?_⟩
      simp [debt, Fintype.card_prod, sq]
    | succ k ih =>
      obtain ⟨K,hkK,hK,hw⟩ := ih (by omega)
      let F := K.image Prod.fst ∪ K.image Prod.snd
      have hf : F.card ≤ 2*m := by
        have := card_union_le (K.image Prod.fst) (K.image Prod.snd)
        dsimp [F]
        have h1 := card_image_le (s := K) (f := Prod.fst)
        have h2 := card_image_le (s := K) (f := Prod.snd)
        omega
      have hf' : (F.card : ℝ) ≤ 2*m := by exact_mod_cast hf
      obtain ⟨u,v,hu,hv,huv,hs⟩ := greedyPair E γ ho hi hg F (by linarith) (debt E K)
        (fun p => exp_pos _)
      have hd (q : α × α) (hq : q ∈ K) : Disjoint ({u,v} : Finset α) {q.1,q.2} := by
        have h1 : q.1 ∈ F := mem_union_left _ (mem_image_of_mem _ hq)
        have h2 : q.2 ∈ F := mem_union_right _ (mem_image_of_mem _ hq)
        rw [disjoint_left]
        intro a ha hq'
        simp only [mem_insert, mem_singleton] at ha hq'
        grind
      have hnew : (u,v) ∉ K := fun h => hu (mem_union_left _ (mem_image_of_mem Prod.fst h))
      refine ⟨insert (u,v) K, by rw [card_insert_of_notMem hnew]; omega, ⟨?_,?_,by simp⟩, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|h
        · exact huv
        · exact hK.distinct p h
      · intro p hp q hq hne
        rcases mem_insert.mp hp with rfl|h <;> rcases mem_insert.mp hq with rfl|h'
        · exact (hne rfl).elim
        · exact hd q h'
        · exact (hd p h).symm
        · exact hK.disjoint p h q h' hne
      · have hstep := sum_le_sum (s := (univ : Finset (α × α))) (fun p _ => debt_step E K (u,v) p hnew)
        rw [sum_sub_distrib, ← sum_div] at hstep
        have hnn : 0 ≤ ∑ p, debt E K p := sum_nonneg fun _ _ => (exp_pos _).le
        rw [Nat.cast_succ, mul_add, mul_one, exp_add, ← mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
        have hupp := mul_le_mul_of_nonneg_left (add_one_le_exp (-(γ^2/8))) hnn
        dsimp only at hstep
        linarith
  obtain ⟨K,hk,hC,hw⟩ := aux m le_rfl
  refine ⟨K,hk,⟨hC.distinct,hC.disjoint,?_⟩⟩
  intro x y
  have h : debt E K (x,y) ≤ exp (-(d:ℝ)) := by
    apply le_trans (single_le_sum (f := debt E K) (fun _ _ => (exp_pos _).le) (mem_univ (x,y)))
    apply hw.trans
    rw [← exp_log hn, ← exp_nat_mul, ← exp_add]
    apply exp_le_exp.mpr
    norm_num
    linarith
  unfold debt at h
  have h' := neg_le_neg_iff.mp (exp_le_exp.mp h)
  exact_mod_cast h'
end Q404
