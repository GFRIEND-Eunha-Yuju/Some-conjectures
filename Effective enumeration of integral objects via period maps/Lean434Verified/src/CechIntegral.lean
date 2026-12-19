import CechPrincipal
import CechSheaf

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

/-- Descent on the site of schemes with single surjective étale covers. -/
theorem integral_presentation {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {D : Atlas (Sp R)} [GroupoidLaws D]
    {a : A ⟶ Sp R} [Etale a] [Surjective a]
    (d : GenericDatum D (Sp.map (algebraMap R K)) a) :
    ∃! e : Datum D a, e.obj = d.obj ∧
      pullback.snd (Sp.map (algebraMap R K)) (base a) ≫
        e.canonicalFrame.val (p1 a) (p2 a) (p1_base a) = d.arrow ∧
      (∀ {T : Scheme.{u}} (b : T ⟶ Sp R) (F G : e.Frame b),
        ∃! r : T ⟶ D.R, ∃ hr : G.CanAct r, G.act r hr = F) ∧
      (∀ {T P : Scheme.{u}} (b : T ⟶ Sp R) (p : P ⟶ T) [Etale p] [Surjective p]
        (F : e.Frame (p ≫ b)), F.Matching → ∃! G : e.Frame b, G.restrict p rfl = F) := by
  obtain ⟨e, ⟨ho, hr⟩, hu⟩ := extend_datum_fraction d
  refine ⟨e, ⟨ho, ?_, ?_, ?_⟩, ?_⟩
  · rw [e.canonicalFrame_transition, hr]
  · intro T b F G
    exact F.principal G
  · intro T P b p _ _ F m
    exact F.sheaf m
  · rintro e' ⟨ho', hr', _, _⟩
    rw [e'.canonicalFrame_transition] at hr'
    exact hu e' ⟨ho', hr'⟩

#print axioms integral_presentation
end
end Bridge434.Cech
