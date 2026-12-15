import Mathlib

namespace Positive
open Set
variable {X I : Type*} [TopologicalSpace X]

def coverCrosses (V : I → Set X) : Prop :=
  ∀ c : I → Bool, (∃ i x, c i = true ∧ x ∈ V i) →
    (∃ i x, c i = false ∧ x ∈ V i) →
    ∃ i j x, c i = true ∧ c j = false ∧ x ∈ V i ∧ x ∈ V j

theorem isPreconnected_cover_iff (S : Set X) (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x ∈ S, ∃ i, x ∈ U i)
    (hp : ∀ i, IsPreconnected (S ∩ U i)) :
    IsPreconnected S ↔ coverCrosses (fun i => S ∩ U i) := by
  classical
  constructor
  · rintro h c ⟨i,x,hi,hx,hxi⟩ ⟨j,y,hj,hy,hyj⟩
    let W (b : Bool) : Set X := ⋃ a : {a // c a = b}, U a.val
    have hw (b : Bool) : IsOpen (W b) := isOpen_iUnion fun a => ho a.val
    have hcover : S ⊆ W true ∪ W false := by
      intro z hz
      obtain ⟨a,ha⟩ := hc z hz
      cases e : c a with
      | true => exact Or.inl (mem_iUnion.mpr ⟨⟨a,e⟩,ha⟩)
      | false => exact Or.inr (mem_iUnion.mpr ⟨⟨a,e⟩,ha⟩)
    obtain ⟨z,hz,ht,hf⟩ := h _ _ (hw true) (hw false) hcover
      ⟨x,hx,mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩⟩ ⟨y,hy,mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp ht
    obtain ⟨b,hb⟩ := mem_iUnion.mp hf
    exact ⟨a.val,b.val,z,a.property,b.property,⟨hz,ha⟩,hz,hb⟩
  · rintro h A B hA hB hAB ⟨x,hx,hxA⟩ ⟨y,hy,hyB⟩
    by_contra hn
    let c : I → Bool := fun i => decide (((S ∩ U i) ∩ A).Nonempty)
    have ht (i : I) : c i = true ↔ ((S ∩ U i) ∩ A).Nonempty := by simp [c]
    have hf (i : I) (z : X) (hz : z ∈ S ∩ U i) (hb : z ∈ B) : c i = false := by
      cases e : c i with
      | false => rfl
      | true =>
        obtain ⟨w,hw,hw'⟩ := hp i A B hA hB (fun _ h' => hAB h'.1)
          ((ht i).mp e) ⟨z,hz,hb⟩
        exact (hn ⟨w,hw.1,hw'⟩).elim
    obtain ⟨i,hi⟩ := hc x hx
    obtain ⟨j,hj⟩ := hc y hy
    obtain ⟨a,b,z,ha,hb,hza,hzb⟩ := h c
      ⟨i,x,(ht i).mpr ⟨x,⟨hx,hi⟩,hxA⟩,hx,hi⟩
      ⟨j,y,hf j y ⟨hy,hj⟩ hyB,hy,hj⟩
    rcases hAB hza.1 with hA' | hB'
    · have e := (ht b).mpr ⟨z,hzb,hA'⟩
      simp [hb] at e
    · have e := hf a z hza hB'
      simp [ha] at e

theorem preconnectedSpace_cover_iff (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hp : ∀ i, IsPreconnected (U i)) :
    PreconnectedSpace X ↔ coverCrosses U := by
  have h := isPreconnected_cover_iff (Set.univ : Set X) U ho (fun x _ => hc x)
    (by simpa using hp)
  simp only [Set.univ_inter] at h
  exact Iff.trans ⟨fun _ => isPreconnected_univ, fun h' => ⟨h'⟩⟩ h

#print axioms isPreconnected_cover_iff
#print axioms preconnectedSpace_cover_iff
end Positive
