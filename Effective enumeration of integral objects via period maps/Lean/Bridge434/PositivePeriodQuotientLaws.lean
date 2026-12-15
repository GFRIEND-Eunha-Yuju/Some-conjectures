import PositiveRETFrameAction
import PositiveRETBundleArrowLaw

namespace Positive
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

structure PeriodQuotientLaws {I X R G : Type} [Group G] (U : I → Set X)
    (s t : R → X) (c : I → I → R → G) : Prop where
  endpoint : ∀ i j r r', s r ∈ U i → t r ∈ U j →
    s r = s r' → t r = t r' → c i j r = c i j r'
  comp : ∀ i j k r r' r'', s r ∈ U i → t r ∈ U j → t r' ∈ U k →
    t r = s r' → s r'' = s r → t r'' = t r' → c j k r' * c i j r = c i k r''

namespace PeriodQuotientLaws
variable {I X R G : Type} [Group G] {U : I → Set X}
    {s t : R → X} {c : I → I → R → G} (h : PeriodQuotientLaws U s t c)
include h

theorem one (i : I) (r : R) (hi : s r ∈ U i) (e : s r = t r) : c i i r = 1 :=
  mul_right_cancel ((h.comp i i i r r r hi (e ▸ hi) (e ▸ hi) e.symm rfl rfl).trans
    (one_mul (c i i r)).symm)

theorem map {Q : Type} [Group Q] (φ : G →* Q) :
    PeriodQuotientLaws U s t (fun i j r => φ (c i j r)) := by
  constructor
  · intro i j r r' hi hj es et
    exact congrArg φ (h.endpoint i j r r' hi hj es et)
  · intro i j k r r' r'' hi hj hk em es et
    rw [← map_mul,h.comp i j k r r' r'' hi hj hk em es et]

variable [TopologicalSpace X] [TopologicalSpace G]
    (B : FiberBundleCore I X G) (hB : B.baseSet = U)
include hB

theorem bundle_endpoint (r r' : R) (es : s r = s r') (et : t r = t r') :
    retBundleArrow B s t c r = retBundleArrow B s t c r' := by
  subst U
  have e := h.endpoint _ _ r r' (B.mem_baseSet_at (s r)) (B.mem_baseSet_at (t r)) es et
  funext z
  unfold retBundleArrow
  rw [e,es,et]

theorem bundle_comp (r r' r'' : R) (em : t r = s r') (es : s r'' = s r)
    (et : t r'' = t r') (z : B.TotalSpace) :
    retBundleArrow B s t c r' (retBundleArrow B s t c r z) =
      retBundleArrow B s t c r'' z := by
  subst U
  exact ret_bundle_arrow_comp B s t c r r' r'' em es et
    (fun i j k hi hj hk => h.comp i j k r r' r'' hi hj hk em es et) z

theorem bundle_one (r : R) (e : s r = t r) (z : B.TotalSpace) (hz : s r = B.proj z) :
    retBundleArrow B s t c r z = z := by
  subst U
  exact ret_bundle_arrow_id B s t c r e (fun i hi => h.one i r hi e) z hz

theorem frame {J : Type} {W : J → Set X} {u : ∀ i, W i → B.TotalSpace}
    {H : Subgroup G} (C : RetFrameCoord W u s t (retDeck B) (retBundleArrow B s t c) H)
    (hinj : ∀ x, Function.Injective (fun g => retDeck B g x)) :
    PeriodQuotientLaws W s t C.ar := by
  constructor
  · intro i j r r' hi hj es et
    apply Subtype.ext
    apply hinj (retBundleArrow B s t c r' (u i ⟨s r',es ▸ hi⟩))
    have e := C.ar_eq i j r hi hj
    rw [h.bundle_endpoint B hB r r' es et] at e
    have e' : retDeck B (C.ar i j r) (retBundleArrow B s t c r' (u i ⟨s r',es ▸ hi⟩)) =
        u j ⟨t r',et ▸ hj⟩ := by simpa only [es,et] using e
    exact e'.trans (C.ar_eq i j r' (es ▸ hi) (et ▸ hj)).symm
  · intro i j k r r' r'' hi hj hk em es et
    exact C.ar_comp hinj (ret_deck_laws B).2.1 i j k r r' r'' em.symm es et hi hj hk
      (fun g => ret_bundle_arrow_deck B s t c r' g _)
      (h.bundle_comp B hB r r' r'' em es et _).symm

end PeriodQuotientLaws
#print axioms PeriodQuotientLaws.frame
end Positive
