import CodeOnto
import CodeTrees
import CodeInsertion

namespace Walsh.Code
open Finset
open scoped Classical

theorem weighted_insert_upper (n h : ℕ)
    (F : Sym2 (layer h).α → ℝ) (G : Multiset (layer h).α → ℝ) (E : ℕ → ℝ)
    (hg : ∀ t ∈ centric h n, 0 ≤ G t ∧ G t ≤ 1)
    (he : ∀ k ≤ n, 2*k ≤ n → ∀ p ∈ bicentric h (n-k), ∀ s ∈ root (layer h).full k,
      |G (p.toMultiset+s) - F p| ≤ E k) :
    ∑ t ∈ centric h n, G t ≤ ∑ k ∈ range (n+1), r k *
      (if 2*k ≤ n then (∑ p ∈ bicentric h (n-k), F p) + E k * bHeight (n-k) h
        else bHeight (n-k) h) := by
  let L := layer h
  let U := root L.full
  let V := root L.low
  let A := exactHeight h
  have hu (k) (s : Multiset L.α) : s ∈ U k ↔ (s.map L.w).sum + 1 = k := by
    simpa using root_mem L.w L.full (fun _ => True) L.pos (by simpa using L.mem) k s
  have hv := root_mem L.w L.low L.P L.pos L.memLow
  have add : ∀ i j x s, x ∈ A i → s ∈ U j → x ::ₘ s ∈ U (i+j) := by
    intro i j x s hx hs
    apply (hu _ _).mpr
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hi : L.w x = i := ((exact_mem h i x).mp hx).1
    have hj := (hu j s).mp hs
    omega
  have avoid : ∀ i j x s, x ∈ A i → s ∈ V j → x ∉ s := by
    intro i j x s hx hs hxs
    exact ((exact_mem h i x).mp hx).2 (((hv j s).mp hs).2 x hxs)
  let S := (range (n+1)).sigma (fun k => U k ×ˢ bicentric h (n-k))
  let f := fun d : Σ _ : ℕ, Multiset L.α × Sym2 L.α => d.2.2.toMultiset + d.2.1
  have maps : ∀ d ∈ S, f d ∈ centric h n := by
    rintro ⟨k,s,p⟩ hd
    obtain ⟨hk,hs⟩ := mem_sigma.mp hd
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hmem := insert_central add avoid (m:=n-k) (k:=k) (p:=p) (s:=s)
      (mem_product.mp hs).2 (mem_product.mp hs).1
    rw [Nat.sub_add_cancel hkn] at hmem
    exact hmem
  have onto : ∀ t ∈ centric h n, ∃ d ∈ S, f d = t := by
    intro t ht
    obtain ⟨k,hk,x,y,z,hz,hxy,rfl⟩ :=
      central_onto A U V L.w L.P (exact_mem h) hu hv n t ht
    refine ⟨⟨k,z,s(x,y)⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_product.mpr ⟨hz,hxy⟩⟩,?_⟩
    change (x ::ₘ y ::ₘ (0 : Multiset L.α)) + z = _
    simp
  calc
    _ ≤ ∑ d ∈ S, G (f d) := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_le_sum
      intro t ht
      obtain ⟨d,hd,hdt⟩ := onto t ht
      have hh := single_le_sum (f := fun i => G (f i))
        (fun i hi => (hg _ (maps i (mem_filter.mp hi).1)).1)
        (mem_filter.mpr ⟨hd,hdt⟩ : d ∈ S.filter (fun i => f i = t))
      rwa [hdt] at hh
    _ ≤ _ := by
      unfold S
      rw [sum_sigma]
      apply sum_le_sum
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [sum_product]
      let B := if 2*k ≤ n then (∑ p ∈ bicentric h (n-k), F p) + E k * bHeight (n-k) h
               else bHeight (n-k) h
      calc
        _ ≤ ∑ _s ∈ U k, B := by
          apply sum_le_sum
          intro s hs
          unfold B
          split
          · next h2 =>
              have bound (p) (hp : p ∈ bicentric h (n-k)) :
                  G (f ⟨k,s,p⟩) ≤ F p + E k := by
                change G (p.toMultiset + s) ≤ _
                linarith [(abs_le.mp (he k hkn h2 p hp s hs)).2]
              refine (sum_le_sum bound).trans ?_
              rw [sum_add_distrib, sum_const, nsmul_eq_mul, bicentric_card, mul_comm]
          · have bound (p) (hp : p ∈ bicentric h (n-k)) :
                G (f ⟨k,s,p⟩) ≤ 1 := by
              exact (hg _ (maps ⟨k,s,p⟩ (mem_sigma.mpr ⟨hk,mem_product.mpr ⟨hs,hp⟩⟩))).2
            refine (sum_le_sum bound).trans ?_
            rw [sum_const, nsmul_eq_mul, mul_one, bicentric_card]
        _ ≤ _ := by
          have hc : ((U k).card : ℝ) = rLe k (h+1) := full_card (h+1) k
          rw [sum_const,nsmul_eq_mul,hc]
          by_cases hk0 : (U k).Nonempty
          · obtain ⟨s,hs⟩ := hk0
            have hB : 0 ≤ B := by
              unfold B
              split
              · next h2 =>
                have pos (p) (hp : p ∈ bicentric h (n-k)) : 0 ≤ F p + E k := by
                  have h0 := (hg _ (maps ⟨k,s,p⟩ (mem_sigma.mpr ⟨hk,mem_product.mpr ⟨hs,hp⟩⟩))).1
                  change 0 ≤ G (p.toMultiset + s) at h0
                  linarith [(abs_le.mp (he k hkn h2 p hp s hs)).2]
                have hh := sum_nonneg pos
                rwa [sum_add_distrib,sum_const,nsmul_eq_mul,bicentric_card,mul_comm] at hh
              · rw [← bicentric_card]; positivity
            exact mul_le_mul_of_nonneg_right (rLe_le_r _ _) hB
          · have hz : k = 0 := by
              by_contra hn
              cases k with
              | zero => contradiction
              | succ j =>
                have hx : ((L.full 1).card : ℝ) = 1 := by
                  rw [show L = layer h by rfl,full_card,rLe_one]
                obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L.full 1).card by
                  exact_mod_cast (show (0:ℝ) < (L.full 1).card by rw [hx];norm_num))
                apply hk0
                refine ⟨Multiset.replicate j x,(hu _ _).mpr ?_⟩
                simp [(L.mem 1 x).mp hx]
            subst k; simp
end Walsh.Code
