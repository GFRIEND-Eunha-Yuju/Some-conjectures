import PositiveRETCoarseOpen

open Topology
namespace Positive
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

abbrev retPair {U V : Type} (p : U → V) := {z : U × U // p z.1 = p z.2}

theorem ret_coarse_pair {I R U V G : Type}
    [TopologicalSpace R] [TopologicalSpace U] [Group G] [TopologicalSpace G]
    (p : U → V) (s t : R → U) (hbase : ∀ r, p (s r) = p (t r))
    (ho : IsOpenMap (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (hs : Function.Surjective (fun r => (⟨(s r,t r),hbase r⟩ : retPair p)))
    (A : I → Set U) (c : I → I → R → G)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' A i ∩ t ⁻¹' A j))
    (heq : ∀ i j r r', s r ∈ A i → t r ∈ A j →
      s r = s r' → t r = t r' → c i j r = c i j r')
    (hm : ∀ i j k r r' r'', s r ∈ A i → t r ∈ A j → t r' ∈ A k →
      t r = s r' → s r'' = s r → t r'' = t r' → c j k r' * c i j r = c i k r'') :
    ∃ d : I → I → retPair p → G,
      (∀ i j, ContinuousOn (d i j) {z | z.val.1 ∈ A i ∧ z.val.2 ∈ A j}) ∧
      (∀ i j r, s r ∈ A i → t r ∈ A j → d i j ⟨(s r,t r),hbase r⟩ = c i j r) ∧
      (∀ i j k x y z (h : p x = p y) (h' : p y = p z),
        x ∈ A i → y ∈ A j → z ∈ A k →
        d j k ⟨(y,z),h'⟩ * d i j ⟨(x,y),h⟩ = d i k ⟨(x,z),h.trans h'⟩) := by
  let q : R → retPair p := fun r => ⟨(s r,t r),hbase r⟩
  have hq : Function.Surjective q := hs
  choose l hl using hq
  have ls (z : retPair p) : s (l z) = z.val.1 := congrArg (fun w : retPair p => w.val.1) (hl z)
  have lt (z : retPair p) : t (l z) = z.val.2 := congrArg (fun w : retPair p => w.val.2) (hl z)
  have eq (i j : I) (r : R) (hi : s r ∈ A i) (hj : t r ∈ A j) :
      c i j (l (q r)) = c i j r :=
    (heq i j r (l (q r)) hi hj (ls (q r)).symm (lt (q r)).symm).symm
  refine ⟨fun i j z => c i j (l z),?_,eq,?_⟩
  · intro i j
    exact ret_open_descend_on q ho hs {z : retPair p | z.val.1 ∈ A i ∧ z.val.2 ∈ A j}
      (c i j) (hc i j) (fun z => c i j (l z))
      (fun r hr => eq i j r hr.1 hr.2)
  · intro i j k x y z h h' hi hj hk
    apply hm
    · rw [ls]; exact hi
    · rw [lt]; exact hj
    · rw [lt]; exact hk
    · exact (lt ⟨(x,y),h⟩).trans (ls ⟨(y,z),h'⟩).symm
    · exact (ls ⟨(x,z),h.trans h'⟩).trans (ls ⟨(x,y),h⟩).symm
    · exact (lt ⟨(x,z),h.trans h'⟩).trans (lt ⟨(y,z),h'⟩).symm

#print axioms ret_coarse_pair
end Positive


