import PositiveLocalRegular
import PositivePatchSpan
import PositiveLocalFraction

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {k J : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp k} {L H : X.Line} {v : J → X.Raw} {m d : ℕ} {s : X.Fn}

theorem regular_single_generator (hv : L.Generates v) {x : X}
    (hs : (L ^ m).Regular x s) :
    ∃ j, ∃ a : X.Fn, a ∈ X.fnLocal x ∧ s = a * X.atGen (v j) ^ m := by
  obtain ⟨j,hj⟩ := hv.exists_isUnit x
  have hn := (hv.reg j x).atGen_ne_zero hj
  have hr := hs.mul (((hv.reg j x).regular_inv hj).pow m)
  rw [inv_pow, mul_inv_cancel, inv_pow] at hr
  refine ⟨j, _, regular_one.mp hr, ?_⟩
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hn), mul_one]

theorem patch_polynomial_span [Fintype J] (P : Patch π) [Nonempty P.U]
    (hv : L.Generates v) (hs : ∀ x ∈ P.U, (L ^ m).Regular x s) :
    letI := π.spFn.toAlgebra
    ∃ a : J → MvPolynomial (Fin P.n) k,
      s = ∑ j, aeval (P.ev X.ptFn) (a j) * X.atGen (v j) ^ m := by
  letI := π.spFn.toAlgebra
  let ρ := Fintype.equivFin J
  let w := fun i => X.atGen (v (ρ.symm i)) ^ m
  suffices ∃ a : Fin (Fintype.card J) → MvPolynomial (Fin P.n) k,
      s = ∑ i, aeval (P.ev X.ptFn) (a i) * w i by
    obtain ⟨a, ha⟩ := this
    refine ⟨fun j => a (ρ j), ?_⟩
    rw [ha, ← Equiv.sum_comp ρ (fun i => aeval (P.ev X.ptFn) (a i) * w i)]
    simp only [w, Equiv.symm_apply_apply]
  apply patch_span P w s
  intro F _ _ x hx hu
  obtain ⟨j,a,ha,he⟩ := regular_single_generator hv (hs x.support hu)
  obtain ⟨p,q,hq,hp⟩ := local_fraction P x hx hu a ha
  refine ⟨q,hq,fun i => if i = ρ j then p else 0, ?_⟩
  rw [he, ← mul_assoc, hp, Finset.sum_eq_single (ρ j)]
  · simp [w]
  · intro i _ hi
    simp [hi]
  · simp

theorem patch_polynomials_of_regular [Fintype J] (e : ProjectiveEmbedding π)
    {t : Fin e.n → X.Raw} (hv : L.Generates v) (ht : H.Generates t)
    (hs : ∀ x, (L ^ m / H ^ d).Regular x s) :
    letI := π.spFn.toAlgebra
    ∀ i, Nonempty (e.patch i).U → ∃ a : J → MvPolynomial (Fin e.n) k,
      s * X.atGen (t i) ^ d =
        ∑ j, aeval ((e.patch i).ev X.ptFn) (a j) * X.atGen (v j) ^ m := by
  letI := π.spFn.toAlgebra
  intro i hi
  apply patch_polynomial_span (e.patch i) hv
  intro x _
  have hr := (hs x).mul ((ht.reg i x).regular.pow d)
  rw [div_mul_cancel] at hr
  exact hr

#print axioms regular_single_generator
#print axioms patch_polynomial_span
#print axioms patch_polynomials_of_regular
end
end Positive
