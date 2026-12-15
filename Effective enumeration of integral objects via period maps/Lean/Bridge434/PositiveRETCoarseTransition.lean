import PositiveRETCoarseOpen

open Topology
namespace Positive
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem ret_coarse_transition {I R U V G : Type}
    [TopologicalSpace R] [TopologicalSpace U] [TopologicalSpace V]
    [Group G] [TopologicalSpace G]
    (p : U → V) (s t : R → U) (hbase : ∀ r, p (s r) = p (t r))
    (ho : IsOpenMap (fun r => (⟨(s r,t r),hbase r⟩ : {z : U × U // p z.1 = p z.2})))
    (hs : Function.Surjective (fun r => (⟨(s r,t r),hbase r⟩ : {z : U × U // p z.1 = p z.2})))
    (A : I → Set U) (W : I → Set V) (u : ∀ i, W i → U)
    (hu : ∀ i, Continuous (u i)) (hp : ∀ i x, p (u i x) = x.val)
    (ha : ∀ i x, u i x ∈ A i)
    (c : I → I → R → G)
    (hc : ∀ i j, ContinuousOn (c i j) (s ⁻¹' A i ∩ t ⁻¹' A j))
    (heq : ∀ i j r r', s r ∈ A i → t r ∈ A j →
      s r = s r' → t r = t r' → c i j r = c i j r')
    (hid : ∀ i r, s r ∈ A i → s r = t r → c i i r = 1)
    (hm : ∀ i j k r r' r'', s r ∈ A i → t r ∈ A j → t r' ∈ A k →
      t r = s r' → s r'' = s r → t r'' = t r' → c j k r' * c i j r = c i k r'') :
    ∃ tr : I → I → V → G,
      (∀ i j, ContinuousOn (tr i j) (W i ∩ W j)) ∧
      (∀ i x, x ∈ W i → tr i i x = 1) ∧
      (∀ i j k x, x ∈ W i → x ∈ W j → x ∈ W k → tr j k x * tr i j x = tr i k x) ∧
      (∀ i j x (hi : x ∈ W i) (hj : x ∈ W j) r,
        s r = u i ⟨x,hi⟩ → t r = u j ⟨x,hj⟩ → tr i j x = c i j r) := by
  classical
  let P := {z : U × U // p z.1 = p z.2}
  let q : R → P := fun r => ⟨(s r,t r),hbase r⟩
  have hq : Function.Surjective q := hs
  choose l hl using hq
  have ls (z : P) : s (l z) = z.val.1 := congrArg (fun w : P => w.val.1) (hl z)
  have lt (z : P) : t (l z) = z.val.2 := congrArg (fun w : P => w.val.2) (hl z)
  let pair (i j : I) : ↥(W i ∩ W j) → P := fun x =>
    ⟨(u i ⟨x.val,x.property.1⟩,u j ⟨x.val,x.property.2⟩),
      (hp i ⟨x.val,x.property.1⟩).trans (hp j ⟨x.val,x.property.2⟩).symm⟩
  let tr (i j : I) (x : V) := if h : x ∈ W i ∩ W j then c i j (l (pair i j ⟨x,h⟩)) else 1
  have val (i j : I) (x : V) (hi : x ∈ W i) (hj : x ∈ W j) :
      tr i j x = c i j (l (pair i j ⟨x,hi,hj⟩)) := dif_pos ⟨hi,hj⟩
  refine ⟨tr,?_,?_,?_,?_⟩
  · intro i j
    let D : Set P := {z | z.val.1 ∈ A i ∧ z.val.2 ∈ A j}
    have hd : ContinuousOn (fun z => c i j (l z)) D := by
      apply ret_open_descend_on q ho hs D (c i j) (hc i j)
      intro r hr
      exact (heq i j r (l (q r)) hr.1 hr.2 (ls (q r)).symm (lt (q r)).symm).symm
    have hpair : Continuous (pair i j) := by
      have h₁ : Continuous (fun x : ↥(W i ∩ W j) => u i ⟨x.val,x.property.1⟩) :=
        (hu i).comp (continuous_subtype_val.subtype_mk _)
      have h₂ : Continuous (fun x : ↥(W i ∩ W j) => u j ⟨x.val,x.property.2⟩) :=
        (hu j).comp (continuous_subtype_val.subtype_mk _)
      exact (h₁.prodMk h₂).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (W i ∩ W j : Set V).domRestrict (tr i j) =
        (fun x => c i j (l (pair i j x))) :=
      funext fun x => val i j x.val x.property.1 x.property.2
    rw [he]
    exact hd.comp_continuous hpair (fun x => ⟨ha i _,ha j _⟩)
  · intro i x hi
    rw [val i i x hi hi]
    exact hid i _ (by rw [ls]; exact ha i _) ((ls (pair i i ⟨x,hi,hi⟩)).trans (lt (pair i i ⟨x,hi,hi⟩)).symm)
  · intro i j k x hi hj hk
    rw [val j k x hj hk,val i j x hi hj,val i k x hi hk]
    apply hm
    · rw [ls]; exact ha i _
    · rw [lt]; exact ha j _
    · rw [lt]; exact ha k _
    · exact (lt (pair i j ⟨x,hi,hj⟩)).trans (ls (pair j k ⟨x,hj,hk⟩)).symm
    · exact (ls (pair i k ⟨x,hi,hk⟩)).trans (ls (pair i j ⟨x,hi,hj⟩)).symm
    · exact (lt (pair i k ⟨x,hi,hk⟩)).trans (lt (pair j k ⟨x,hj,hk⟩)).symm
  · intro i j x hi hj r hr ht
    rw [val i j x hi hj]
    exact heq i j _ r (by rw [ls]; exact ha i _) (by rw [lt]; exact ha j _)
      ((ls _).trans hr.symm) ((lt _).trans ht.symm)

#print axioms ret_coarse_transition
end Positive



