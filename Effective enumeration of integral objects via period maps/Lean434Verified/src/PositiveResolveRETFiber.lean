import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

open AlgebraicGeometry CategoryTheory Topology
namespace Positive

theorem retFiber {Y X : SFT (Sp ℂ)} (r : Y ⟶ X) (s : (Sp ℂ).pt ℂ) (b : X.pt s)
    (hc : ConnectedSpace ↥(Limits.pullback r.hom b.val.hom)) :
    ConnectedSpace ↥((r.pt : Y.pt s → X.pt s) ⁻¹' {b}) := by
  have : ConnectedSpace (r.hom.An b.val) := (r.hom.connected_an_fiber b.val).mpr hc
  have overBase (y : r.hom.An b.val) : Y.π.pt y.val = s := by
    rw [← r.over, Scheme.pt.pt_comp, y.property, b.property]
  let liftPoint : r.hom.An b.val → Y.pt s := fun y => ⟨y.val, overBase y⟩
  have liftFiber (y : r.hom.An b.val) :
      liftPoint y ∈ (r.pt : Y.pt s → X.pt s) ⁻¹' {b} :=
    Subtype.ext y.property
  let lift : r.hom.An b.val → ↥((r.pt : Y.pt s → X.pt s) ⁻¹' {b}) :=
    fun y => ⟨liftPoint y, liftFiber y⟩
  have contPoint : Continuous liftPoint := by
    apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    exact continuous_subtype_val
  have cont : Continuous lift := by
    apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    exact contPoint
  have surj : Function.Surjective lift := by
    intro y
    have eq : r.pt y.val = b := y.property
    exact ⟨⟨y.val.val, congrArg (fun x : X.pt s => x.val) eq⟩, rfl⟩
  have : PreconnectedSpace ↥((r.pt : Y.pt s → X.pt s) ⁻¹' {b}) :=
    surj.denseRange.preconnectedSpace cont
  obtain ⟨y⟩ := (inferInstance : Nonempty (r.hom.An b.val))
  have : Nonempty ↥((r.pt : Y.pt s → X.pt s) ⁻¹' {b}) := ⟨lift y⟩
  constructor <;> infer_instance

end Positive
