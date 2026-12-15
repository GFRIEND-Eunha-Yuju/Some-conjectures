import PositiveRETCoarseCompare
import PositiveRETCoarseTransition
open Topology
namespace Positive
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem ret_coarse_data {I J R U V G : Type}
    [TopologicalSpace R] [TopologicalSpace U] [TopologicalSpace V]
    [Group G] [TopologicalSpace G]
    (p : U → V) (hcont : Continuous p) (s t : R → U) (hbase : ∀ r, p (s r) = p (t r))
    (ho : IsOpenMap (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (hs : Function.Surjective (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (A : I → Set U) (W : J → Set V) (a : J → I) (u : ∀ j, W j → U)
    (hu : ∀ j, Continuous (u j)) (hp : ∀ j x, p (u j x) = x.val)
    (ha : ∀ j x, u j x ∈ A (a j))
    (c : I → I → R → G)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' A i ∩ t ⁻¹' A j))
    (heq : ∀ i j r r', s r ∈ A i → t r ∈ A j →
      s r = s r' → t r = t r' → c i j r = c i j r')
    (hm : ∀ i j k r r' r'', s r ∈ A i → t r ∈ A j → t r' ∈ A k →
      t r = s r' → s r'' = s r → t r'' = t r' → c j k r' * c i j r = c i k r'')
    (hid : ∀ i r, s r ∈ A i → s r = t r → c i i r = 1) :
    ∃ (tr : J → J → V → G) (M : I → J → U → G),
      (∀ j l, ContinuousOn (tr j l) (W j ∩ W l)) ∧
      (∀ j x, x ∈ W j → tr j j x = 1) ∧
      (∀ j l m x, x ∈ W j → x ∈ W l → x ∈ W m → tr l m x * tr j l x = tr j m x) ∧
      (∀ i j, ContinuousOn (M i j) (A i ∩ p ⁻¹' W j)) ∧
      (∀ i k j l r, s r ∈ A i → t r ∈ A k → p (s r) ∈ W j → p (t r) ∈ W l →
        M k l (t r) * c i k r = tr j l (p (s r)) * M i j (s r)) := by
  obtain ⟨tr,hcont',h1,hm',htr⟩ := ret_coarse_transition p s t hbase ho hs
    (fun j => A (a j)) W u hu hp ha (fun j l => c (a j) (a l))
    (fun j l => hc (a j) (a l)) (fun j l => heq (a j) (a l))
    (fun j => hid (a j)) (fun j l m => hm (a j) (a l) (a m))
  obtain ⟨M,hM,_,hcomp⟩ := ret_coarse_compare p hcont s t hbase ho hs A W a u hu hp ha
    c hc heq hm tr htr
  exact ⟨tr,M,hcont',h1,hm',hM,hcomp⟩

#print axioms ret_coarse_data
end Positive
