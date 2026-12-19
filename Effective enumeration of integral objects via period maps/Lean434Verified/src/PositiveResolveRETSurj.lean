import PositiveResolveRETBase
import PositiveResolveRETFixedSFT

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem resolve_pt_surjective {T X Y : SFT (Sp ℂ)} {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] (r : Y ⟶ X) (f : E → X.pt s)
    (hf : Function.Surjective f) (p : T ⟶ Y) (e : resolvePull r f ≃ₜ T.pt s)
    (he : ∀ z, p.pt (e z) = z.val.1) :
    Function.Surjective (p.pt : T.pt s → Y.pt s) := by
  intro y
  obtain ⟨b,hb⟩ := hf (r.pt y)
  exact ⟨e ⟨(y,b), hb.symm⟩, he _⟩

#print axioms resolve_pt_surjective
end Positive
