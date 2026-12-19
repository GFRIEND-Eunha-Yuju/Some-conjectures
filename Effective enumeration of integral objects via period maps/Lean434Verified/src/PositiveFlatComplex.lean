import Mathlib
import AlgebraicOracle
import OAI.NumberTheory.Transcendence.Geo.Point.Basic

open AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 1400000

private theorem flat_embedding {R F : Type} [CommRing R] [IsDomain R] [Field F]
    (f : R →+* F) (hf : Function.Injective f) : f.Flat := by
  let g : FractionRing R →+* F := IsFractionRing.lift hf
  have he : g.comp (algebraMap R (FractionRing R)) = f := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap hf x
  have h : (algebraMap R (FractionRing R)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors R))
  rw [← he]
  exact h.comp (RingHom.Flat.of_isField (Field.toIsField _) g)

theorem flat_complex (A : Subalgebra qbar ℂ) : A.val.toRingHom.Flat :=
  flat_embedding A.val.toRingHom (fun _ _ h => Subtype.ext h)

theorem dominant_complex (A : Subalgebra qbar ℂ) : IsDominant (Sp.map A.val.toRingHom) := by
  constructor
  change DenseRange (PrimeSpectrum.comap A.val.toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have h : Function.Injective A.val.toRingHom := fun _ _ he => Subtype.ext he
  rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
  exact bot_le

#print axioms flat_complex
#print axioms dominant_complex
end Positive
