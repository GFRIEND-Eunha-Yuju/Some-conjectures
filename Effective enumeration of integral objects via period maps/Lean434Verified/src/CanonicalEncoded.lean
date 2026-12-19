import CanonicalProblem
import SingleEncoded
import UnitCode

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

abbrev CanonicalCode := Coeff × EqPatch × HeightCode × Recipe

def canonicalInput (c : CanonicalCode) : Input :=
  singleInput c.1 c.2.1 c.2.2.1 c.2.2.1 (unitContactCode c.2.2.2)

/-- The height code is supplied only once and the equation of the boundary
is fixed by the construction. -/
def CanonicalDatum.valid (d : CanonicalDatum) (α : d.k) (c : CanonicalCode) : Prop :=
  c.1.Represents α ∧ c.2.1.Encodes α d.chart ∧
    d.height.Realizes (𝟙 d.X) d.chart α c.2.2.1 ∧
    d.embedding.HasCode α d.chart c.2.2.2

theorem CanonicalDatum.encoded (d : CanonicalDatum) (α : d.k) (c : CanonicalCode)
    (h : d.valid α c) : d.problem.Encoded α (canonicalInput c) := by
  obtain ⟨hl, hq, hk, hr⟩ := h
  exact singleInput_encoded d.problem α d.chart c.1 c.2.1 c.2.2.1 c.2.2.1
    (unitContactCode c.2.2.2) rfl rfl rfl hl hq hk hk
    (unitContact_presented (unitContact d.emptySet d.embedding) α d.chart c.2.2.2 rfl rfl hr)

#print axioms CanonicalDatum.encoded

end Q478.External
