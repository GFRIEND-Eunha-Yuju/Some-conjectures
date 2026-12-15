import PositiveRETLocalSection
import Mathlib

namespace Positive
noncomputable section
set_option maxHeartbeats 1800000

variable {I X R E G : Type} [Group G]

structure RetFrameCoord (U : I → Set X) (u : ∀ i, U i → E)
    (s t : R → X) (a : G → E → E) (L : R → E → E) (H : Subgroup G) where
  tr : I → I → X → H
  ar : I → I → R → H
  tr_eq : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
    a (tr i j x) (u i ⟨x,hi⟩) = u j ⟨x,hj⟩
  ar_eq : ∀ i j r (hi : s r ∈ U i) (hj : t r ∈ U j),
    a (ar i j r) (L r (u i ⟨s r,hi⟩)) = u j ⟨t r,hj⟩

variable {U : I → Set X} {u : ∀ i, U i → E}
    {s t : R → X} {a : G → E → E} {L : R → E → E} {H : Subgroup G}

theorem ret_frame_coord (U : I → Set X) (u : ∀ i, U i → E)
    (s t : R → X) (a : G → E → E) (L : R → E → E) (S : Set G)
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
    (hS : ∀ i j r (hi : s r ∈ U i) (hj : t r ∈ U j),
      ∃ g ∈ S, a g (u j ⟨t r,hj⟩) = L r (u i ⟨s r,hi⟩))
    (e : X → R) (es : ∀ x, s (e x) = x) (et : ∀ x, t (e x) = x)
    (el : ∀ i x (hi : x ∈ U i), L (e x) (u i ⟨x,hi⟩) = u i ⟨x,hi⟩) :
    Nonempty (RetFrameCoord U u s t a L (Subgroup.closure S)) := by
  classical
  have aux (i j : I) (r : R) : ∃ c : Subgroup.closure S,
      ∀ (hi : s r ∈ U i) (hj : t r ∈ U j),
      a c (L r (u i ⟨s r,hi⟩)) = u j ⟨t r,hj⟩ := by
    by_cases h : s r ∈ U i ∧ t r ∈ U j
    · obtain ⟨g,hg,he⟩ := hS i j r h.1 h.2
      refine ⟨⟨g⁻¹,(Subgroup.closure S).inv_mem (Subgroup.subset_closure hg)⟩,?_⟩
      intro hi hj
      change a g⁻¹ _ = _
      rw [← he,← hm,inv_mul_cancel,h1]
    · exact ⟨1,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose c hc using aux
  refine ⟨⟨fun i j x => c i j (e x),c,?_,hc⟩⟩
  intro i j x hi hj
  have h := hc i j (e x) (by rwa [es]) (by rwa [et])
  simpa only [es,et,el] using h

namespace RetFrameCoord
variable (C : RetFrameCoord U u s t a L H)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x))
include C hinj

theorem tr_one (h1 : ∀ x, a 1 x = x) (i : I) (x : X) (hi : x ∈ U i) :
    C.tr i i x = 1 := by
  apply Subtype.ext
  exact hinj _ ((C.tr_eq i i x hi hi).trans (h1 _).symm)

include hm
theorem tr_mul (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    C.tr j k x * C.tr i j x = C.tr i k x := by
  apply Subtype.ext
  apply hinj (u i ⟨x,hi⟩)
  simp only [Subgroup.coe_mul,hm,C.tr_eq i j x hi hj,C.tr_eq j k x hj hk,C.tr_eq i k x hi hk]

theorem ar_change (he : ∀ r g i (hi : s r ∈ U i),
    L r (a g (u i ⟨s r,hi⟩)) = a g (L r (u i ⟨s r,hi⟩)))
    (i j i' j' : I) (r : R) (hi : s r ∈ U i) (hj : t r ∈ U j)
    (hi' : s r ∈ U i') (hj' : t r ∈ U j') :
    C.ar i' j' r * C.tr i i' (s r) = C.tr j j' (t r) * C.ar i j r := by
  apply Subtype.ext
  apply hinj (L r (u i ⟨s r,hi⟩))
  change a ((C.ar i' j' r : G) * (C.tr i i' (s r) : G)) _ =
    a ((C.tr j j' (t r) : G) * (C.ar i j r : G)) _
  rw [hm,hm,← he r _ i hi,C.tr_eq i i' (s r) hi hi',
    C.ar_eq i' j' r hi' hj',C.ar_eq i j r hi hj,C.tr_eq j j' (t r) hj hj']

end RetFrameCoord
end
end Positive
