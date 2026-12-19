import PositiveRETCoarsePair

open Topology
namespace Positive
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem ret_coarse_compare {I J R U V G : Type}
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
    (tr : J → J → V → G)
    (htr : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j) r,
      s r = u i ⟨x,hi⟩ → t r = u j ⟨x,hj⟩ → tr i j x = c (a i) (a j) r) :
    ∃ M : I → J → U → G,
      (∀ i j, ContinuousOn (M i j) (A i ∩ p ⁻¹' W j)) ∧
      (∀ i j x (hi : x ∈ A i) (hj : p x ∈ W j) r,
        s r = x → t r = u j ⟨p x,hj⟩ → M i j x = c i (a j) r) ∧
      (∀ i k j l r, s r ∈ A i → t r ∈ A k → p (s r) ∈ W j → p (t r) ∈ W l →
        M k l (t r) * c i k r = tr j l (p (s r)) * M i j (s r)) := by
  classical
  obtain ⟨d,hd,he,hdm⟩ := ret_coarse_pair p s t hbase ho hs A c hc heq hm
  let pair (j : J) (x : U) (hj : p x ∈ W j) : retPair p :=
    ⟨(x,u j ⟨p x,hj⟩),(hp j ⟨p x,hj⟩).symm⟩
  let M (i : I) (j : J) (x : U) :=
    if hj : p x ∈ W j then d i (a j) (pair j x hj) else 1
  have val (i : I) (j : J) (x : U) (hj : p x ∈ W j) :
      M i j x = d i (a j) (pair j x hj) := dif_pos hj
  refine ⟨M,?_,?_,?_⟩
  · intro i j
    let D := A i ∩ p ⁻¹' W j
    let g : D → retPair p := fun x => pair j x.val x.property.2
    have hg : Continuous g := by
      have hu' : Continuous (fun x : D => u j ⟨p x.val,x.property.2⟩) :=
        (hu j).comp ((hcont.comp continuous_subtype_val).subtype_mk _)
      exact (continuous_subtype_val.prodMk hu').subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    have e : D.domRestrict (M i j) = d i (a j) ∘ g :=
      funext fun x => val i j x.val x.property.2
    change Continuous (D.domRestrict (M i j))
    rw [e]
    exact (hd i (a j)).comp_continuous hg (fun x => ⟨x.property.1,ha j _⟩)
  · intro i j x hi hj r hr ht
    have e : pair j x hj = ⟨(s r,t r),hbase r⟩ := Subtype.ext (Prod.ext hr.symm ht.symm)
    rw [val i j x hj,e]
    exact he i (a j) r (hr.symm ▸ hi) (ht.symm ▸ ha j ⟨p x,hj⟩)
  · intro i k j l r hi hk hj hl
    have hb := hbase r
    let y := u j ⟨p (s r),hj⟩
    let z := u l ⟨p (t r),hl⟩
    have hy : p y = p (s r) := hp j ⟨p (s r),hj⟩
    have hz : p z = p (t r) := hp l ⟨p (t r),hl⟩
    have ey : y ∈ A (a j) := ha j _
    have ez : z ∈ A (a l) := ha l _
    have hyz := hy.trans (hb.trans hz.symm)
    have et : tr j l (p (s r)) = d (a j) (a l) ⟨(y,z),hyz⟩ := by
      obtain ⟨w,hw⟩ := hs ⟨(y,z),hyz⟩
      have sw : s w = y := congrArg (fun b : retPair p => b.val.1) hw
      have tw : t w = z := congrArg (fun b : retPair p => b.val.2) hw
      have hl' : p (s r) ∈ W l := hb.symm ▸ hl
      have tw' : t w = u l ⟨p (s r),hl'⟩ :=
        tw.trans (congrArg (u l) (Subtype.ext hb.symm))
      rw [htr j l _ hj hl' w sw tw',← hw]
      exact (he _ _ w (sw.symm ▸ ey) (tw.symm ▸ ez)).symm
    rw [val k l _ hl,val i j _ hj,et,← he i k r hi hk]
    exact (hdm i k (a l) (s r) (t r) z hb hz.symm hi hk ez).trans
      (hdm i (a j) (a l) (s r) y z hy.symm hyz hi ey ez).symm

#print axioms ret_coarse_compare
end Positive


