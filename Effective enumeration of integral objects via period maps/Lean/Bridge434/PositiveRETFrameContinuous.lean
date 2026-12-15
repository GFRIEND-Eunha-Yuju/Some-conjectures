import PositiveRETFrameCoord

namespace Positive.RetFrameCoord
set_option maxHeartbeats 1800000

variable {I X R E G : Type} [Group G]
    {U : I → Set X} {u : ∀ i, U i → E}
    {s t : R → X} {a : G → E → E} {L : R → E → E} {H : Subgroup G}
    (C : RetFrameCoord U u s t a L H)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (hm : ∀ g h x, a (g * h) x = a g (a h x))
include C hinj

theorem ar_id (i j : I) (x : X) (r : R) (hs : s r = x) (ht : t r = x)
    (hi : x ∈ U i) (hj : x ∈ U j) (he : L r (u i ⟨x,hi⟩) = u i ⟨x,hi⟩) :
    C.ar i j r = C.tr i j x := by
  have h := C.ar_eq i j r (by rwa [hs]) (by rwa [ht])
  have h' : a (C.ar i j r) (u i ⟨x,hi⟩) = u j ⟨x,hj⟩ := by
    simpa only [hs,ht,he] using h
  exact Subtype.ext (hinj _ (h'.trans (C.tr_eq i j x hi hj).symm))

include hm in
theorem ar_comp (i j k : I) (r p q : R) (hst : s p = t r)
    (hs : s q = s r) (ht : t q = t p)
    (hi : s r ∈ U i) (hj : t r ∈ U j) (hk : t p ∈ U k)
    (he : ∀ g, L p (a g (L r (u i ⟨s r,hi⟩))) = a g (L p (L r (u i ⟨s r,hi⟩))))
    (hc : L q (u i ⟨s r,hi⟩) = L p (L r (u i ⟨s r,hi⟩))) :
    C.ar j k p * C.ar i j r = C.ar i k q := by
  have hp : a (C.ar j k p) (L p (u j ⟨t r,hj⟩)) = u k ⟨t p,hk⟩ := by
    simpa only [hst] using C.ar_eq j k p (by rwa [hst]) hk
  have hq : a (C.ar i k q) (L q (u i ⟨s r,hi⟩)) = u k ⟨t p,hk⟩ := by
    simpa only [hs,ht] using C.ar_eq i k q (by rwa [hs]) (by rwa [ht])
  apply Subtype.ext
  apply hinj (L q (u i ⟨s r,hi⟩))
  change a ((C.ar j k p : G) * (C.ar i j r : G)) _ = a (C.ar i k q) _
  rw [hq,hc,hm,← he,C.ar_eq i j r hi hj,hp]

variable [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace G]
    (f : E → X) (h : IsCoveringMap f) (hu : ∀ i, Continuous (u i))
    (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
include f h hu ha hover

theorem tr_continuous (i j : I) : ContinuousOn (C.tr i j) (U i ∩ U j) := by
  rw [continuousOn_iff_continuous_restrict]
  let v : ↥(U i ∩ U j) → E := fun x => u i ⟨x.val,x.property.1⟩
  let w : ↥(U i ∩ U j) → E := fun x => u j ⟨x.val,x.property.2⟩
  have hv : Continuous v := (hu i).comp (continuous_subtype_val.subtype_mk _)
  have hw : Continuous w := (hu j).comp (continuous_subtype_val.subtype_mk _)
  exact ret_transition_continuous f h v w hv hw (fun g : H => a g)
    (fun g => ha g) (fun g => hover g) (fun x _ _ he => Subtype.ext (hinj x he))
    _ (fun x => C.tr_eq i j x.val x.property.1 x.property.2)

theorem ar_continuous [TopologicalSpace R] (hs : Continuous s) (ht : Continuous t)
    (hc : ∀ {Y : Type} [TopologicalSpace Y] (r : Y → R) (x : Y → E),
      Continuous r → Continuous x → (∀ y, f (x y) = s (r y)) →
      Continuous (fun y => L (r y) (x y)))
    (hf : ∀ i x, f (u i x) = x.val) (i j : I) :
    ContinuousOn (C.ar i j) (s ⁻¹' U i ∩ t ⁻¹' U j) := by
  rw [continuousOn_iff_continuous_restrict]
  let D := ↥(s ⁻¹' U i ∩ t ⁻¹' U j)
  let v : D → E := fun r => u i ⟨s r.val,r.property.1⟩
  let w : D → E := fun r => u j ⟨t r.val,r.property.2⟩
  have hv : Continuous v := (hu i).comp ((hs.comp continuous_subtype_val).subtype_mk _)
  have hw : Continuous w := (hu j).comp ((ht.comp continuous_subtype_val).subtype_mk _)
  exact ret_transition_continuous f h _ w
    (hc Subtype.val v continuous_subtype_val hv (fun _ => hf i _)) hw
    (fun g : H => a g) (fun g => ha g) (fun g => hover g)
    (fun x _ _ he => Subtype.ext (hinj x he)) _
    (fun r => C.ar_eq i j r.val r.property.1 r.property.2)

end Positive.RetFrameCoord
