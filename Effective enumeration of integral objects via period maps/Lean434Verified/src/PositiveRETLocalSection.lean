import Mathlib

namespace Positive
open Topology

variable {E X I G : Type} [TopologicalSpace E] [TopologicalSpace X]

theorem ret_local_sections [LocallyPathConnectedSpace X] (f : E → X) (h : IsCoveringMap f)
    (hsurj : Function.Surjective f) (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
    (hsimple : ∀ i, (U i).Nonempty → SimplyConnectedSpace (U i)) :
    ∃ s : ∀ i, U i → E, (∀ i, Continuous (s i)) ∧ ∀ i z, f (s i z) = z.val := by
  have lift (i : I) : ∃ s : U i → E, Continuous s ∧ ∀ z, f (s z) = z.val := by
    by_cases hi : (U i).Nonempty
    · letI := hsimple i hi
      letI := (hopen i).locallyPathConnectedSpace
      obtain ⟨x,hx⟩ := hi
      obtain ⟨y,hy⟩ := hsurj x
      obtain ⟨s,⟨_,hs⟩,_⟩ := h.existsUnique_continuousMap_lifts
        (⟨Subtype.val,continuous_subtype_val⟩ : C(U i, X)) ⟨x,hx⟩ y hy
      exact ⟨s,s.continuous,fun z => congrFun hs z⟩
    · have no (z : U i) : False := hi ⟨z.val,z.property⟩
      exact ⟨fun z => (no z).elim, continuous_of_const fun z _ => (no z).elim,
        fun z => (no z).elim⟩
  choose s hc hs using lift
  exact ⟨s,hc,hs⟩

variable [Group G]

theorem ret_local_transitions (f : E → X) (h : IsCoveringMap f)
    (U : I → Set X) (hpre : ∀ i j, IsPreconnected (U i ∩ U j))
    (s : ∀ i, U i → E) (hc : ∀ i, Continuous (s i)) (hs : ∀ i z, f (s i z) = z.val)
    (a : G → E → E) (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ t : I → I → G, ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      a (t i j) (s i ⟨x,hi⟩) = s j ⟨x,hj⟩ := by
  have pair (i j : I) : ∃ g : G, ∀ x (hi : x ∈ U i) (hj : x ∈ U j),
      a g (s i ⟨x,hi⟩) = s j ⟨x,hj⟩ := by
    letI : PreconnectedSpace ↥(U i ∩ U j) := isPreconnected_iff_preconnectedSpace.mp (hpre i j)
    by_cases hij : (U i ∩ U j).Nonempty
    · obtain ⟨x,hi,hj⟩ := hij
      obtain ⟨g,hg⟩ := htrans (s i ⟨x,hi⟩) (s j ⟨x,hj⟩) (by rw [hs,hs])
      let l : ↥(U i ∩ U j) → U i := fun z => ⟨z.val,z.property.1⟩
      let r : ↥(U i ∩ U j) → U j := fun z => ⟨z.val,z.property.2⟩
      have cl : Continuous l := continuous_subtype_val.subtype_mk _
      have cr : Continuous r := continuous_subtype_val.subtype_mk _
      have eq := h.eq_of_comp_eq ((ha g).comp ((hc i).comp cl)) ((hc j).comp cr)
        (by funext z; simp only [Function.comp_apply,hover,hs]; rfl) ⟨x,hi,hj⟩ hg
      exact ⟨g,fun y hy hz => congrFun eq ⟨y,hy,hz⟩⟩
    · exact ⟨1,fun x hi hj => (hij ⟨x,hi,hj⟩).elim⟩
  choose t ht using pair
  exact ⟨t,ht⟩

theorem ret_transition_continuous {Y : Type} [TopologicalSpace Y] [TopologicalSpace G]
    (f : E → X) (h : IsCoveringMap f) (u v : Y → E) (hu : Continuous u) (hv : Continuous v)
    (a : G → E → E) (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (t : Y → G) (ht : ∀ y, a (t y) (u y) = v y) : Continuous t := by
  apply continuous_def.mpr
  intro S _
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have he : f ∘ (a (t y) ∘ u) = f ∘ v := by
    funext z
    exact (hover (t y) (u z)).trans ((hover (t z) (u z)).symm.trans (congrArg f (ht z)))
  have ho := h.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus ((ha (t y)).comp hu) hv he
  apply Filter.mem_of_superset (ho.mem_nhds (show a (t y) (u y) = v y from ht y))
  intro z hz
  have eq : t z = t y := hinj (u z) ((ht z).trans (Eq.symm hz))
  exact show t z ∈ S from eq.symm ▸ (show t y ∈ S from hy)

end Positive
