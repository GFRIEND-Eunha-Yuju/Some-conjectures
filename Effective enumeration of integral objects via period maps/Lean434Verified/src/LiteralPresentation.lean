import JacGenerator
import RepLine
import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta Bridge434.Jac

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [IsProper π] [Smooth π]
    {L : X.Line} {m n : ℕ} {v : Fin m → X.Raw} {w : Fin n → X.Raw}

theorem represents_empty_pullback :
    Comparison.Represents (Geometry.canonical π)
      (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅))) :=
  (represents_empty_fixed π).trans
    ((Scheme.Modules.pullbackId X).app (FixedRank.logCanonicalBundle π
      (vanishing (X := X) ∅))).symm

noncomputable def rawPresentation (hp : (Geometry.canonical π * L).Generates v)
    (hn : L.Generates w) :
    Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅))) where
  pos := rawGenerator hp
  neg := rawGenerator hn
  presents := (represents_empty_pullback π).mul (Comparison.represents_sheaf L)

#print axioms rawPresentation

end Q478.External
