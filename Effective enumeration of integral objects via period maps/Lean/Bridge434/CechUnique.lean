import CechExtend

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

private theorem datum_eq {S A : Scheme.{u}} {D : Atlas S} {a : A ⟶ S}
    {e e' : Datum D a} (ho : e.obj = e'.obj) (hr : e.arrow = e'.arrow) :
    e = e' := by
  cases e
  cases e'
  dsimp only at ho hr
  cases ho
  cases hr
  rfl

theorem extend_datum_unique {S X A : Scheme.{u}} {D : Atlas S}
    {f : X ⟶ S} {a : A ⟶ S} [QuasiCompact f] [QuasiSeparated f] [Smooth a]
    (hf : IntegralLLP f) (d : GenericDatum D f a) :
    ∃! e : Datum D a, e.obj = d.obj ∧ pullback.snd f (base a) ≫ e.arrow = d.arrow := by
  obtain ⟨e, ho, hr⟩ := extend_datum hf d
  refine ⟨e, ⟨ho, hr⟩, ?_⟩
  rintro e' ⟨ho', hr'⟩
  apply datum_eq (ho'.trans ho.symm)
  apply arrow_unique D.s D.t D.over (overlap_llp hf a a)
  · rw [e'.source, e.source, ho', ho]
  · rw [e'.target, e.target, ho', ho]
  · exact hr'.trans hr.symm

theorem extend_datum_fraction {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {D : Atlas (Sp R)} {a : A ⟶ Sp R} [Smooth a]
    (d : GenericDatum D (Sp.map (algebraMap R K)) a) :
    ∃! e : Datum D a, e.obj = d.obj ∧
      pullback.snd (Sp.map (algebraMap R K)) (base a) ≫ e.arrow = d.arrow :=
  extend_datum_unique (fraction_llp R K) d

#print axioms extend_datum_unique
#print axioms extend_datum_fraction
end Bridge434.Cech
