import PositiveNodeOpen
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false

private theorem radical_factor {R F : Type} [CommRing R] [Field F] (I : Ideal R)
    (φ : R →+* F) :
    I ≤ RingHom.ker φ ↔ ∃ z : Sp F ⟶ Sp (R ⧸ I.radical),
      z ≫ Sp.map (Ideal.Quotient.mk I.radical) = Sp.map φ := by
  constructor
  · intro h
    have hz : ∀ a ∈ I.radical, φ a = 0 := by
      intro a ha
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp ha
      have e : φ (a ^ n) = 0 := h hn
      rw [map_pow] at e
      exact IsNilpotent.eq_zero ⟨n,e⟩
    refine ⟨Sp.map (Ideal.Quotient.lift I.radical φ hz), ?_⟩
    rw [← Sp.map_comp]
    apply congrArg Sp.map
    apply RingHom.ext
    intro a
    rfl
  · rintro ⟨z,hz⟩ a ha
    have he : (Sp.pre z).comp (Ideal.Quotient.mk I.radical) = φ := by
      apply ZeroJoin.ring_ext
      change Sp.map ((Sp.pre z).comp (Ideal.Quotient.mk I.radical)) = Sp.map φ
      rw [Sp.map_comp,Sp.map_pre,hz]
    change φ a = 0
    rw [← he,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha),
      map_zero]

private theorem tensor_substitution {F U : Type} [Field F] [CommRing U] {k : ℕ}
    (l : Fin k → U) (x : U →+* F) (p : MvPolynomial (Fin k) F) :
    tensorEval x (eval₂ (Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U).toRingHom
      (fun i => (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] F ⊗[ℤ] U) (l i)) p) =
      aeval (fun i => x (l i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, aeval_C]
    exact tensorEval_left x a
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [eval₂_mul, eval₂_X, map_mul, hp, tensorEval_right, map_mul, aeval_X]

theorem node_scheme {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) (u : Eqns k) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)),
      IsClosedImmersion ι ∧ AlgebraicGeometry.IsReduced Z ∧ NodeImage T ι u := by
  let I : Ideal (qbar ⊗[ℤ] U) := Ideal.span {t | ∃ p ∈ u,
    eval₂ (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom
      (fun i => (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] qbar ⊗[ℤ] U) (T.l i)) p = t}
  refine ⟨Sp ((qbar ⊗[ℤ] U) ⧸ I.radical), Sp.map (Ideal.Quotient.mk I.radical), ?_, ?_, ?_⟩
  · unfold Sp.map
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  · rw [affine_isReduced_iff]
    change _root_.IsReduced ((qbar ⊗[ℤ] U) ⧸ I.radical)
    rw [← Ideal.isRadical_iff_quotient_reduced]
    intro x hx
    rwa [Ideal.radical_idem] at hx
  · intro y
    change coordinates T y ∈ points u ↔ ∃ z : Sp qbar ⟶ Sp ((qbar ⊗[ℤ] U) ⧸ I.radical),
      z ≫ Sp.map (Ideal.Quotient.mk I.radical) = Sp.map (tensorEval (coord T.u y))
    rw [← radical_factor]
    unfold I
    rw [Ideal.span_le]
    constructor
    · rintro hy _ ⟨p,hp,rfl⟩
      exact (tensor_substitution T.l (coord T.u y) p).trans (hy p hp)
    · intro h p hp
      exact (tensor_substitution T.l (coord T.u y) p).symm.trans (h ⟨p,hp,rfl⟩)

#print axioms node_scheme
end Positive
