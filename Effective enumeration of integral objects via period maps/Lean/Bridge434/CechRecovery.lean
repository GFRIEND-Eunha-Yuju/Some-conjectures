import CechGeneric
import CechIntegral
import CechEquivariant

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

theorem integral_recovery {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {D : Atlas (Sp R)} [GroupoidLaws D]
    {a : A ⟶ Sp R} [Etale a] [Surjective a]
    (d : GenericDatum D (Sp.map (algebraMap R K)) a) :
    ∃ e : Datum D a, e.obj = d.obj ∧
      (∀ {T : Scheme.{u}} (b : T ⟶ Sp K), ∃ E :
        e.Frame (b ≫ Sp.map (algebraMap R K)) ≃ d.Frame b,
        ∀ (F : e.Frame (b ≫ Sp.map (algebraMap R K))) {V : Scheme.{u}}
          (g : V ⟶ T) (x : V ⟶ A)
          (h : g ≫ b ≫ Sp.map (algebraMap R K) = x ≫ a),
          (E F).val g x h = F.val g x h) ∧
      (∀ {T : Scheme.{u}} (b : T ⟶ Sp R) (F G : e.Frame b),
        ∃! r : T ⟶ D.R, ∃ hr : G.CanAct r, G.act r hr = F) ∧
      (∀ {T P : Scheme.{u}} (b : T ⟶ Sp R) (p : P ⟶ T) [Etale p] [Surjective p]
        (F : e.Frame (p ≫ b)), F.Matching → ∃! G : e.Frame b, G.restrict p rfl = F) := by
  obtain ⟨e, ⟨ho, hr, hp, hs⟩, _⟩ := integral_presentation d
  rw [e.canonicalFrame_transition] at hr
  refine ⟨e, ho, ?_, hp, hs⟩
  intro T b
  refine ⟨genericEquiv d e ho hr b, ?_⟩
  intro F V g x h
  rfl

#print axioms integral_recovery
end
end Bridge434.Cech
