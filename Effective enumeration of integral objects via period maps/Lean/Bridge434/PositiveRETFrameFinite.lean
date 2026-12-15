import PositiveSAArrowFinite
import PositiveRETGoodCover
import PositiveRETLocalSection
open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_frame_finite {R X : SchFT ℂ} (s t : R ⟶ X)
    {E G : Type} [TopologicalSpace E] [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (f : E → X.ratPt) (h : IsCoveringMap f) (hf : Function.Surjective f)
    (a : G → E → E) (ha : ∀ g, Continuous (a g)) (hover : ∀ g x, f (a g x) = f x)
    (hinj : ∀ x, Function.Injective (fun g => a g x))
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y)
    (L : R.ratPt → E → E) (hL : ∀ r x, f x = s.pt r → f (L r x) = t.pt r)
    (hc : ∀ {Y : Type} [TopologicalSpace Y] (r : Y → R.ratPt) (x : Y → E),
      Continuous r → Continuous x → (∀ y, f (x y) = s.pt (r y)) →
      Continuous (fun y => L (r y) (x y))) :
    ∃ (n : ℕ) (U : Fin n → Set X.ratPt) (u : ∀ i, U i → E) (S : Set G),
      SA.GoodCover Set.univ U ∧ (∀ i, Continuous (u i)) ∧ (∀ i x, f (u i x) = x.val) ∧
      S.Finite ∧ ∀ i j (r : R.ratPt) (hi : s.pt r ∈ U i) (hj : t.pt r ∈ U j),
        ∃ g ∈ S, a g (u j ⟨t.pt r,hj⟩) = L r (u i ⟨s.pt r,hi⟩) := by
  have := ret_ratPt_locallyPathConnected X
  obtain ⟨n,U,hU,hcU,_⟩ := ret_good_cover X
  obtain ⟨u,hu,he⟩ := ret_local_sections f h hf U hU.isOpen
    (fun i hi => by have := hcU i hi; infer_instance)
  let D (i j : Fin n) := {r : R.ratPt // s.pt r ∈ U i ∧ t.pt r ∈ U j}
  let v (i j : Fin n) (r : D i j) := u i ⟨s.pt r.val,r.property.1⟩
  let w (i j : Fin n) (r : D i j) := u j ⟨t.pt r.val,r.property.2⟩
  have aux (i j : Fin n) (r : D i j) : ∃ g, a g (w i j r) = L r.val (v i j r) :=
    htrans _ _ ((he j _).trans (hL _ _ (he i _)).symm)
  choose b hb using aux
  have hcont (i j : Fin n) : Continuous (b i j) := by
    have hv : Continuous (v i j) := (hu i).comp
      (((s.hom.continuous_an s.over).comp continuous_subtype_val).subtype_mk _)
    have hw : Continuous (w i j) := (hu j).comp
      (((t.hom.continuous_an t.over).comp continuous_subtype_val).subtype_mk _)
    exact ret_transition_continuous f h (w i j) _ hw
      (hc Subtype.val (v i j) continuous_subtype_val hv (fun _ => he i _))
      a ha hover hinj (b i j) (hb i j)
  refine ⟨n,U,u,_,hU,hu,he,sa_arrow_finite s t hU b hcont,?_⟩
  intro i j r hi hj
  let z : D i j := ⟨r,hi,hj⟩
  exact ⟨b i j z,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,z,rfl⟩⟩,hb i j z⟩

#print axioms ret_frame_finite
end Positive
