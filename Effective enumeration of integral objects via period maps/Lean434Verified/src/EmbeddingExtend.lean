import PlaceFiber
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.PlaceFiber

/-- Match two embeddings of a number field by identifying polynomial algebras on
bases of the same size, then extending the identification to algebraic closures.
The two ambient types are separate so they can carry different `K`-actions. -/
private theorem extend_on_basis (K : Type) [Field K] [NumberField K]
    {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B]
    [IsAlgClosed A] [IsAlgClosed B] (i : K →+* A) (j : K →+* B)
    {ι : Type} {x : ι → A} {y : ι → B}
    (hx : IsTranscendenceBasis ℚ x) (hy : IsTranscendenceBasis ℚ y) :
    ∃ e : A ≃+* B, e.toRingHom.comp i = j := by
  let _ := i.toAlgebra
  let _ := j.toAlgebra
  have hx' : IsTranscendenceBasis K x :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).mp hx
  have hy' : IsTranscendenceBasis K y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).mp hy
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx'
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis y hy'
  let φ : Algebra.adjoin K (Set.range x) ≃ₐ[K] Algebra.adjoin K (Set.range y) :=
    hx'.1.aevalEquiv.symm.trans hy'.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv A B φ.toRingEquiv, RingHom.ext fun k => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap A B φ.toRingEquiv
    (algebraMap K (Algebra.adjoin K (Set.range x)) k)).trans
      (congrArg (algebraMap (Algebra.adjoin K (Set.range y)) B) (φ.commutes k))

/-- Every complex embedding of `K` is the chosen inclusion precomposed on spectra
with an automorphism of `Spec ℂ`. No continuity of the field automorphism is asserted. -/
theorem extend_complex (K : IntermediateField ℚ ℂ) [NumberField K] (σ : K →+* ℂ) :
    ∃ τ : Sp ℂ ≅ Sp ℂ, τ.hom ≫ affineMap K ℂ = Sp.map σ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨e, he⟩ := extend_on_basis K (algebraMap K ℂ) σ hs hs
  refine ⟨⟨Sp.map e.toRingHom, Sp.map e.symm.toRingHom, ?_, ?_⟩, ?_⟩
  · rw [← Sp.map_comp, show e.toRingHom.comp e.symm.toRingHom =
      RingHom.id _ from RingHom.ext e.apply_symm_apply, Sp.map_id]
  · rw [← Sp.map_comp, show e.symm.toRingHom.comp e.toRingHom =
      RingHom.id _ from RingHom.ext e.symm_apply_apply, Sp.map_id]
  · change Sp.map e.toRingHom ≫ Sp.map (algebraMap K ℂ) = Sp.map σ
    rw [← Sp.map_comp, he]

end Positive.PlaceFiber

#print axioms Positive.PlaceFiber.extend_complex
