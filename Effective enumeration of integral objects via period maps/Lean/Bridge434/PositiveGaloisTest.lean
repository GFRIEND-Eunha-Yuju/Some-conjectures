import PositiveGaloisCore

open OAI.NumberTheory.Transcendence
namespace Positive

def GaloisTest (K : IntermediateField ℚ ℂ) {k : ℕ} (f g : Eqns k) : Prop :=
  ∃ σ : GK K, g = galoisCut σ f

end Positive
