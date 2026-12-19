import Big
import EmptyNC
import UnitContact
import RepLine

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

noncomputable section

/-- The geometric, as yet uncoded, data of a single chart and a presentation
of the log canonical bundle with empty boundary. -/
structure CanonicalDatum where
  k : Type
  [field : Field k]
  [nf : NumberField k]
  X : Scheme.{0}
  π : X ⟶ sp k
  [proper : IsProper π]
  [smooth : Smooth π]
  [integral : IsIntegral X]
  projective : OAI.NumberTheory.Vojta.Projective π
  H : X.Line
  ample : H.IsAmple
  m : ℕ
  positive : 0 < m
  sectionK : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤)
  nonzero : sectionK ≠ 0
  chart : Patch π
  nonempty : (chart.U : Set X).Nonempty
  height : Presentation (pb (𝟙 X) (FixedRank.logCanonicalBundle π (vanishing (X := X) ∅)))
  embedding : ProjectiveEmbedding π

attribute [instance] CanonicalDatum.field CanonicalDatum.nf

theorem CanonicalDatum.empty (d : CanonicalDatum) :
    (vanishing (X := d.X) ∅).support = ⊥ := empty_support d.X

theorem CanonicalDatum.emptySet (d : CanonicalDatum) :
    ((vanishing (X := d.X) ∅).support : Set d.X) = ⊥ := by
  rw [d.empty]
  rfl

def CanonicalDatum.problem (d : CanonicalDatum) : Solvers.Problem :=
  letI := d.proper
  letI := d.smooth
  letI := d.integral
  { K := d.k
    X := d.X
    π := d.π
    proper := d.proper
    smooth := d.smooth
    integral := d.integral
    D := vanishing (X := d.X) ∅
    nc := empty_nc d.π
    err := FixedRank.logCanonicalBundle d.π (vanishing (X := d.X) ∅)
    line := (represents_empty_fixed d.π).line
    big := big_of_nonzero_section d.π (represents_empty_fixed d.π)
      d.ample d.positive d.sectionK d.nonzero
    Y := d.X
    f := 𝟙 d.X
    integralY := d.integral
    projective := by simpa using d.projective
    patches := [d.chart]
    iso_over := by
      intro p _
      infer_instance
    nonempty := ⟨d.chart, List.mem_singleton.mpr rfl, d.nonempty⟩
    hKD := d.height
    hA := d.height
    contact := Sum.inr (unitContact d.emptySet d.embedding)
    b := 1
    ε := 1
    degree_pos := le_rfl
    eps_pos := zero_lt_one }

#print axioms CanonicalDatum.problem

end
end Q478.External
