import WholeFieldCertificate

/-! # §3: equality of scheme morphisms after extension of the base field -/

open AlgebraicGeometry CategoryTheory Bridge434.Cech

namespace Positive.Whole

/-- A field-extension pullback detects equality of maps to any scheme. -/
theorem field_base_cancel {K L : Type} [Field K] [Field L] (i : K →+* L)
    {Z Z₀ S : Scheme.{0}} {π : Z₀ ⟶ Sp K} {π' : Z ⟶ Sp L} {f : Z ⟶ Z₀}
    (sq : IsPullback f π' π (Sp.map i)) (g h : Z₀ ⟶ S) (e : f ≫ g = f ≫ h) : g = h := by
  obtain ⟨_, hsur, hflat⟩ := field_fpqc i
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsur
  have : Flat f := MorphismProperty.of_isPullback (P := @Flat) sq.flip hflat
  have : Epi f := Flat.epi_of_flat_of_surjective f
  exact (cancel_epi f).mp e

#print axioms field_base_cancel

end Positive.Whole
