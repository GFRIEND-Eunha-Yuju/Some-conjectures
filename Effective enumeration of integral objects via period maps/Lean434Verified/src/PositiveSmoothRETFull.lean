import PositiveSmoothRET
import PositiveSmoothRETAssembly

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Analytic

namespace Positive
theorem smoothRETFull {X : SFT (Sp ℂ)} [Smooth X.π] {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (f : E → X.pt s) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    ∃ (Y : SFT (Sp ℂ)) (p : Y ⟶ X) (e : E ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f := by
  letI : FiniteRET := ret_assembled
  exact smoothRET f hp hl

#print axioms ret_assembled
#print axioms smoothRETFull
end Positive
