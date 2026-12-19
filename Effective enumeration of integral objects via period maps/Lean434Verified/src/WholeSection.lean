import WholeAtlasCertificate

/-! # Canonical sections for the hyperplane of an atlas certificate -/

open AlgebraicGeometry CategoryTheory Bridge434.Jac
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta.Geometry

namespace Positive.Whole

variable {F : IntermediateField ℚ ℂ} {Y : Scheme.{0}} {ρ : Y ⟶ Sp F}
  [Smooth ρ] [IsIntegral Y]

/-- Bigness supplies a nonzero section after subtracting the hyperplane of the
specified embedding. The embedding itself gives properness over the field. -/
theorem hyperplaneSection_of_big (e : ProjectiveEmbedding ρ) (hb : Big (canonical ρ)) :
    HyperplaneSection e := by
  have : IsProjective ρ :=
    ⟨⟨e.ι, Finite.of_surjective e.index e.index.surjective, e.j, e.closed⟩⟩
  have : IsProper ρ := IsProjective.isProper ρ
  have := (pullLine_ample e).compactSpace
  have := (pullLine_ample e).isSeparated
  obtain ⟨m, hm, he⟩ := hb.exists_eff_div (pullLine e)
  exact ⟨m, hm, nonzero_section_of_eff ρ _ he⟩

/-- If only projectivity is given, number the coordinates of a projective
embedding and use its own hyperplane for the section. -/
theorem exists_hyperplaneSection_of_big [hp : IsProjective ρ] (hb : Big (canonical ρ)) :
    ∃ e : ProjectiveEmbedding ρ, HyperplaneSection e := by
  obtain ⟨ι, hι, j, hj⟩ := hp.embedding
  let _ := Fintype.ofFinite ι
  let e : ProjectiveEmbedding ρ := ⟨ι, _, (Fintype.equivFin ι).symm, j, hj⟩
  exact ⟨e, hyperplaneSection_of_big e hb⟩

#print axioms hyperplaneSection_of_big
#print axioms exists_hyperplaneSection_of_big

end Positive.Whole
