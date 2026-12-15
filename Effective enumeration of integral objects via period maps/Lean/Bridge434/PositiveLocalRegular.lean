import JacPull
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {k J : Type} [Field k] [Fintype J] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp k} {L H : X.Line} {v : J → X.Raw} {m d : ℕ} {s : X.Fn}

theorem regular_sum_pow (hv : L.Generates v) (x : X) (m : ℕ) (a : J → X.Fn)
    (ha : ∀ j, a j ∈ X.fnLocal x) :
    (L ^ m).Regular x (∑ j, a j * X.atGen (v j) ^ m) := by
  unfold Regular
  rw [Finset.mul_sum]
  apply sum_mem
  intro j _
  rw [mul_left_comm]
  exact mul_mem (ha j) (((hv.reg j x).regular).pow m)

theorem regular_div_pow_of_mul {t : X.Raw} {x : X}
    (ht : H.RegAt x t) (hu : IsUnit (t x))
    (h : L.Regular x (s * X.atGen t ^ d)) :
    (L / H ^ d).Regular x s := by
  have hn := ht.atGen_ne_zero hu
  have hr := h.mul ((ht.regular_inv hu).pow d)
  rw [inv_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hn), mul_one] at hr
  rw [div_eq_mul_inv]
  exact hr

theorem regular_of_patch_sum (e : ProjectiveEmbedding π) {t : Fin e.n → X.Raw}
    (hv : L.Generates v) (ht : H.Generates t)
    (hu : ∀ i x, x ∈ (e.patch i).U → IsUnit (t i x))
    (h : ∀ i, Nonempty (e.patch i).U → ∃ a : J → X.Fn,
      (∀ j x, x ∈ (e.patch i).U → a j ∈ X.fnLocal x) ∧
      s * X.atGen (t i) ^ d = ∑ j, a j * X.atGen (v j) ^ m) :
    ∀ x, (L ^ m / H ^ d).Regular x s := by
  intro x
  obtain ⟨P,hP,hx⟩ := e.patches_cover x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  obtain ⟨a, ha, he⟩ := h i ⟨⟨x,hx⟩⟩
  apply regular_div_pow_of_mul (ht.reg i x) (hu i x hx)
  rw [he]
  exact regular_sum_pow hv x m a (fun j => ha j x hx)

theorem patch_aeval_mem_fnLocal (P : Patch π) (p : MvPolynomial (Fin P.n) k)
    (x : X) (hx : x ∈ P.U) :
    letI := π.spFn.toAlgebra
    aeval (P.ev X.ptFn) p ∈ X.fnLocal x := by
  letI := π.spFn.toAlgebra
  rw [← P.eval_ev (x := X.ptFn) π.pt_ptFn_sp p, X.eval_ptFn]
  exact ⟨P.eval p x, (P.chart.reg_eval p x hx).toFn⟩

theorem regular_of_patch_polynomials (e : ProjectiveEmbedding π) {t : Fin e.n → X.Raw}
    (hv : L.Generates v) (ht : H.Generates t)
    (hu : ∀ i x, x ∈ (e.patch i).U → IsUnit (t i x))
    (h : letI := π.spFn.toAlgebra
      ∀ i, Nonempty (e.patch i).U → ∃ a : J → MvPolynomial (Fin e.n) k,
        s * X.atGen (t i) ^ d =
          ∑ j, aeval ((e.patch i).ev X.ptFn) (a j) * X.atGen (v j) ^ m) :
    ∀ x, (L ^ m / H ^ d).Regular x s := by
  letI := π.spFn.toAlgebra
  apply regular_of_patch_sum e hv ht hu
  intro i hi
  obtain ⟨a, he⟩ := h i hi
  exact ⟨fun j => aeval ((e.patch i).ev X.ptFn) (a j),
    fun j x hx => patch_aeval_mem_fnLocal (e.patch i) (a j) x hx, he⟩

#print axioms regular_of_patch_sum
#print axioms regular_of_patch_polynomials
end
end Positive

