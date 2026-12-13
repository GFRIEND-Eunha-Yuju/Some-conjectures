import HamiltonFactorReachCount
import HamiltonFactorReachGrowth

namespace Q404
open scoped Classical
open Finset

private lemma reach_cover {α : Type} [Fintype α] {U V W : Finset α}
    (h : ∀ z ∈ U, z ∉ V → z ∈ W) : (U.card : ℝ) ≤ V.card + (W.card : ℝ) := by
  have hh : U ⊆ V ∪ W := by
    intro z hz
    exact mem_union.mpr (or_iff_not_imp_left.mpr (h z hz))
  exact_mod_cast (card_le_card hh).trans (card_union_le _ _)

theorem reach_end {α : Type} [Fintype α] (E : α → α → Prop) (ν τ γ ξ : ℝ)
    (hn : 32 < Fintype.card α * ν ^ 3) (hv : 0 < ν) (ht : ν ≤ τ)
    (hg : 2 * τ + ξ < γ) (hγ : γ < 1) (hξ : 0 < ξ) (hsmall : ξ < ν^2/4)
    (hex : Robust E ν τ) (hout : MinDegree E γ) (hin : MinDegree (flip E) γ)
    (x : α) (p : Equiv.Perm α) (P : Equiv.Perm α → Prop)
    (hstep : ∀ q : Equiv.Perm α, q = p ∨ P q → ∃ B : Finset α, x ∈ B ∧
      (B.card : ℝ) ≤ ξ * Fintype.card α + 1 ∧
      ∀ w, w ∉ B → E (q.symm x) w → P (Equiv.swap x w * q)) :
    ∃ r : Equiv.Perm α, P r ∧ E (r.symm x) x := by
  let N : ℝ := Fintype.card α
  haveI : Nonempty α := ⟨x⟩
  have hN : 0 < N := by unfold N; positivity
  let close (k : ℕ) (q : Equiv.Perm α) := ∃ D : Finset α, D.card ≤ 2*k ∧
    ∀ w, w ∉ D → q.symm w = p.symm w
  let S (k : ℕ) := univ.filter (fun i => ∃ q : Equiv.Perm α, P q ∧ q.symm x = i ∧ close k q)
  have extend (k : ℕ) (q : Equiv.Perm α) (hq : q = p ∨ P q) (hc : close k q) :
      ∃ B : Finset α, (B.card : ℝ) ≤ ξ*N+1 ∧
        ∀ w, w ∉ B → E (q.symm x) w → q.symm w ∈ S (k+1) := by
    obtain ⟨B, _, hB, hb⟩ := hstep q hq
    obtain ⟨D, hD, hd⟩ := hc
    refine ⟨B, hB, fun w hw he => mem_filter.mpr
      ⟨mem_univ _, Equiv.swap x w * q, hb w hw he, ?_, insert x (insert w D), ?_, ?_⟩⟩
    · change q.symm ((Equiv.swap x w).symm x) = _
      simp
    · have := card_insert_le x (insert w D)
      have := card_insert_le w D
      omega
    · intro z hz
      simp only [mem_insert, not_or] at hz
      change q.symm ((Equiv.swap x w).symm z) = _
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hz.1 hz.2.1, hd z hz.2.2]
  have img (k : ℕ) : ((S k).image p).card = (S k).card := card_image_of_injective _ p.injective
  have first : γ*N ≤ ((S 1).card : ℝ) + (ξ*N+1) := by
    obtain ⟨B,hB,hb⟩ := extend 0 p (.inl rfl) ⟨∅, by simp, fun _ _ => rfl⟩
    have hh : ((univ.filter (E (p.symm x))).card : ℝ) ≤ B.card + (((S 1).image p).card : ℝ) := by
      apply reach_cover
      intro z hz h
      exact mem_image.mpr ⟨_, hb z h (mem_filter.mp hz).2, p.apply_symm_apply _⟩
    rw [img] at hh
    exact (hout _).trans (hh.trans (by linarith))
  have grow (k : ℕ) (_hk : 1 ≤ k) (hl : τ*N ≤ ((S k).card : ℝ))
      (hu : ((S k).card : ℝ) ≤ (1-τ)*N) :
      (((S k).card : ℝ) + ν*N - (S (k+1)).card) * (ν*N) ≤ N * (ξ*N+1 + 2*k) := by
    let R := univ.filter fun j => ν*N ≤ (((S k).filter (fun i => E i j)).card : ℝ)
    let T := R \ (S (k+1)).image p
    have hf : ∀ i, ∃ F : Finset α, i ∈ S k → (F.card : ℝ) ≤ ξ*N+1+2*k ∧
        ∀ w ∈ T, E i w → w ∈ F := by
      intro i
      by_cases hi : i ∈ S k
      · obtain ⟨q,hq,eq,hc⟩ := (mem_filter.mp hi).2
        obtain ⟨B,hB,hb⟩ := extend k q (.inr hq) hc
        obtain ⟨D,hD,hd⟩ := hc
        refine ⟨B ∪ D, fun _ => ⟨?_, ?_⟩⟩
        · have hd' : (D.card : ℝ) ≤ 2*k := by exact_mod_cast hD
          exact le_trans (by exact_mod_cast card_union_le B D :
            ((B ∪ D).card : ℝ) ≤ B.card + (D.card : ℝ)) (add_le_add hB hd')
        · intro w hw he
          by_contra h
          rw [mem_union, not_or] at h
          rw [← eq] at he
          have hh := hb w h.1 he
          rw [hd w h.2] at hh
          exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨_, hh, p.apply_symm_apply _⟩)
      · exact ⟨∅,fun h => (hi h).elim⟩
    choose f hf' using hf
    have hc := reach_count E (S k) T f ν (ξ*N+1+2*k) (by positivity)
      (fun i hi => (hf' i hi).1) (fun i hi => (hf' i hi).2)
      (fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).2)
    have cover : (R.card : ℝ) ≤ ((S (k+1)).image p).card + (T.card : ℝ) :=
      reach_cover (fun z hz h => mem_sdiff.mpr ⟨hz,h⟩)
    rw [img] at cover
    have hh : ((S k).card : ℝ) + ν*N ≤ R.card := hex (S k) hl hu
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (hh.trans cover))
      (mul_pos hv hN).le) hc
  obtain ⟨k,hk⟩ := reach_growth N ν τ γ ξ (fun k => ((S k).card : ℝ)) hN hn hv ht hg hγ hξ hsmall
    first (fun k => by unfold N; exact_mod_cast card_le_univ (S k)) grow
  by_contra bad
  let U := univ.filter (flip E x)
  have hd : Disjoint U (S k) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨q,hq,eq,_⟩ := (mem_filter.mp h).2
    exact bad ⟨q,hq,by rw [eq]; exact (mem_filter.mp hz).2⟩
  have hh : (U.card : ℝ) + (S k).card ≤ N := by
    unfold N
    exact_mod_cast (card_union_of_disjoint hd ▸ card_le_univ (U ∪ S k) :
      U.card + (S k).card ≤ Fintype.card α)
  have hU : γ*N ≤ U.card := hin x
  have hgt := mul_lt_mul_of_pos_right (show τ < γ by linarith) hN
  linarith

end Q404

