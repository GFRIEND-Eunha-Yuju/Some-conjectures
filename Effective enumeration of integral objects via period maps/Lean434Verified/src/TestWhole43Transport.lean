import WindowInertia

/-! §4.1: descent on the atlas of all charts. The real algebra on a chart is
its own centralizer; neither a global reference fibre nor a base point occurs. -/
open Q478.Hodge Q478.Hodge.PeriodTransport Filter Topology
noncomputable section
namespace Positive.TransportAdapter.Charts
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R I G D : Type} [TopologicalSpace X] [TopologicalSpace R]
  [Group G] [MulAction G D] {U : I → Set X} {f : I → X → D} {s t : R → X}
  (A : Charts G U f s t) (E : Type) [AddCommGroup E] [Module ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- Multiplication in the groupoid refined by all chart pairs. -/
theorem whole_comp (m : Composition s t) (z : Pairs s t) (i j k : I)
    (hi : s z.val.1 ∈ U i) (hj : t z.val.1 ∈ U j) (hk : t z.val.2 ∈ U k) :
    ((A.span i j).transport ℝ E ⟨z.val.1, hi, hj⟩).trans
      ((A.span j k).transport ℝ E ⟨z.val.2, show s z.val.2 ∈ U j from z.property ▸ hj, hk⟩) =
    (A.span i k).transport ℝ E ⟨m.mul z, by change s (m.mul z) ∈ U i; rwa [m.src],
      by change t (m.mul z) ∈ U k; rwa [m.tgt]⟩ := by
  let p : (A.span i j).Pairs (A.span j k) :=
    ⟨(⟨z.val.1, hi, hj⟩, ⟨z.val.2, show s z.val.2 ∈ U j from z.property ▸ hj, hk⟩), Subtype.ext z.property⟩
  have hc : Continuous (A.compose m i j k) := by
    unfold compose
    apply Continuous.subtype_mk
    apply m.cont.comp
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
      (continuous_subtype_val.comp continuous_subtype_val.snd)
  let forget (w : (A.span i j).Pairs (A.span j k)) : Pairs s t :=
    ⟨(w.val.1.val, w.val.2.val), congrArg Subtype.val w.property⟩
  exact (A.span i j).pair_cocycle ℝ E (A.span j k) (A.span i k)
    ((A.ht.comp continuous_subtype_val).subtype_mk _) (z := p) hc.continuousAt
    (Eventually.of_forall fun w => Subtype.ext (m.src (forget w)).symm)
    (Eventually.of_forall fun w => Subtype.ext (m.tgt (forget w)).symm)

/-- Pulling back the three changes along the unit section makes their
transport idempotent, hence the identity. No assumption on inertia is used. -/
theorem whole_unit (e : X → R) (he : Continuous e) (es : ∀ x, s (e x) = x)
    (et : ∀ x, t (e x) = x) (i : I) (x : X) (hi : x ∈ U i) :
    (A.span i i).transport ℝ E ⟨e x, by change s (e x) ∈ U i; rwa [es],
      by change t (e x) ∈ U i; rwa [et]⟩ = AlgEquiv.refl := by
  let a : U i → ↥(s ⁻¹' U i ∩ t ⁻¹' U i) := fun y => ⟨e y.val, by
    change s (e y.val) ∈ U i ∧ t (e y.val) ∈ U i
    rw [es, et]
    exact ⟨y.property, y.property⟩⟩
  have ha : Continuous a := (he.comp continuous_subtype_val).subtype_mk _
  have hs : (A.span i i).src ∘ a = id := funext fun y => Subtype.ext (es y.val)
  have ht : (A.span i i).tgt ∘ a = id := funext fun y => Subtype.ext (et y.val)
  have ho : IsOpenMap ((A.span i i).src ∘ a) := by
    rw [hs]
    exact fun S hS => by simpa using hS
  have h := (A.span i i).cocycle ℝ E (A.span i i) (A.span i i) (z := ⟨x, hi⟩)
    ha.continuousAt ha.continuousAt ha.continuousAt ho (EventuallyEq.refl _ _)
    (ht.trans hs.symm).eventuallyEq (EventuallyEq.refl _ _)
  apply AlgEquiv.ext
  intro u
  apply ((A.span i i).transport ℝ E (a ⟨x,hi⟩)).injective
  exact DFunLike.congr_fun h u

end Positive.TransportAdapter.Charts
#print axioms Positive.TransportAdapter.Charts.whole_comp
#print axioms Positive.TransportAdapter.Charts.whole_unit
