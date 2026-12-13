import CodeTrees
import CodeInsertion

namespace Walsh.Code
open Finset
open scoped Classical

theorem weighted_insert_lower (h n : ℕ) (F : Sym2 (layer h).α → ℝ)
    (G : Multiset (layer h).α → ℝ) (err : ℕ → ℝ)
    (hg : ∀ t ∈ centric h n, 0 ≤ G t)
    (close : ∀ k ≤ n, ∀ p ∈ bicentric h (n-k), ∀ s ∈ root (layer h).full k,
      |G (p.toMultiset + s) - F p| ≤ err k) :
    (∑ k ∈ (range (n+1)).filter (· ≤ h+1), r k *
      max 0 ((∑ p ∈ bicentric h (n-k), F p) - err k * bHeight (n-k) h)) ≤
      ∑ t ∈ centric h n, G t := by
  let L := layer h
  let V := root L.low
  let U := root L.full
  let K := (range (n+1)).filter (· ≤ h+1)
  let f := fun (z : Multiset L.α × Sym2 L.α) => z.2.toMultiset + z.1
  let D := fun k => V k ×ˢ bicentric h (n-k)
  let I := fun k => (D k).image f
  have hu (j : ℕ) (s : Multiset L.α) : s ∈ U j ↔ (s.map L.w).sum + 1 = j := by
    simpa [U] using root_mem L.w L.full (fun _ => True) L.pos (by simpa using L.mem) j s
  have hv := root_mem L.w L.low L.P L.pos L.memLow
  have sub (k) : V k ⊆ U k := fun s hs => (hu k s).mpr ((hv k s).mp hs).1
  have avoid : ∀ i j x s, x ∈ exactHeight h i → s ∈ V j → x ∉ s := by
    intro i j x s hx hs hxs
    exact ((exact_mem h i x).mp hx).2 (((hv j s).mp hs).2 x hxs)
  have add : ∀ i j x s, x ∈ exactHeight h i → s ∈ U j → x ::ₘ s ∈ U (i+j) := by
    intro i j x s hx hs
    apply (hu _ _).mpr
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hi : L.w x = i := ((exact_mem h i x).mp hx).1
    have hj := (hu j s).mp hs
    omega
  have land (k) (hk : k ≤ n) (p) (hp : p ∈ bicentric h (n-k)) (s) (hs : s ∈ V k) :
      p.toMultiset + s ∈ centric h n := by
    have hl := insert_central add avoid hp (sub k hs)
    rw [Nat.sub_add_cancel hk] at hl
    exact hl
  have inj (i j) (x y : Multiset L.α × Sym2 L.α) (hx : x ∈ D i) (hy : y ∈ D j)
      (e : f x = f y) : i = j ∧ x = y := by
    obtain ⟨hs,hp⟩ := mem_product.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp hy
    obtain ⟨ep,es⟩ := insertion_injective avoid hp hs hq ht e
    have ex := (hu i x.1).mp (sub i hs)
    have ey := (hu j y.1).mp (sub j ht)
    rw [es] at ex
    exact ⟨ex.symm.trans ey,Prod.ext es ep⟩
  have hd : Set.PairwiseDisjoint (K : Set ℕ) I := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,e⟩ := mem_image.mp hj
    exact hij (inj i j y z hy hz e.symm).1
  have incl : K.biUnion I ⊆ centric h n := by
    intro t ht
    obtain ⟨k,hk,hi⟩ := mem_biUnion.mp ht
    obtain ⟨⟨s,p⟩,hp,rfl⟩ := mem_image.mp hi
    exact land k (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
      p (mem_product.mp hp).2 s (mem_product.mp hp).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (fun t ht _ => hg t ht) :
    (∑ t ∈ K.biUnion I, G t) ≤ ∑ t ∈ centric h n, G t)
  · rw [sum_biUnion hd]
    refine sum_le_sum fun k hk => ?_
    have hkn := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
    have cardV : ((V k).card : ℝ) = r k := (low_card h k).trans
      (rLe_eq_r k h (mem_filter.mp hk).2)
    unfold I
    rw [sum_image (show Set.InjOn f (D k : Set _) from
      fun x hx y hy he => (inj k k x y hx hy he).2)]
    unfold D
    rw [sum_product, ← cardV, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    refine max_le (sum_nonneg (fun p hp => hg _ (land k hkn p hp s hs))) ?_
    rw [← bicentric_card, mul_comm (err k), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    exact sub_le_comm.mp (by linarith only [(abs_le.mp (close k hkn p hp s (sub k hs))).1] :
      F p - G (p.toMultiset + s) ≤ err k)


end Walsh.Code
