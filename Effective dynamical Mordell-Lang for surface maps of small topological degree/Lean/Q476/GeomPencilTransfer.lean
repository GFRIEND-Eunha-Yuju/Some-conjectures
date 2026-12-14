import Mathlib
import Q476.GeomPencilHomogeneous

/-!
# Specializing a pencil relation through the coordinate algebra

First pull the equality back along the injection into the function field.
Only the coordinate algebra is then evaluated at a point of the cone.
-/

namespace Q476.GeomPencilTransfer

open MvPolynomial

variable {K A E ι : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem map_pair {B : Type*} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (b c : A) (P : MvPolynomial (Fin 2) K) :
    φ (aeval ![b, c] P) = aeval ![φ b, φ c] P := by
  induction P using MvPolynomial.induction_on with
  | C u => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
    rw [map_mul, map_mul, map_mul, hu, aeval_X, aeval_X]
    fin_cases i <;> rfl

private theorem eval_pair (ψ : A →ₐ[K] K) (b c : A) (P : MvPolynomial (Fin 2) K) :
    ψ (aeval ![b, c] P) = eval ![ψ b, ψ c] P := by
  induction P using MvPolynomial.induction_on with
  | C u => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
    rw [map_mul, map_mul, map_mul, hu, aeval_X, eval_X]
    fin_cases i <;> rfl

/-- Evaluation at a common zero factors through the coordinate quotient. -/
theorem quotient_points (I : Ideal (MvPolynomial ι K)) :
    ∀ q ∈ zeroLocus K I, ∃ ψ : (MvPolynomial ι K ⧸ I) →ₐ[K] K,
      ∀ G, ψ (Ideal.Quotient.mkₐ K I G) = eval q G := by
  intro q hq
  refine ⟨Ideal.Quotient.liftₐ I (aeval q) (fun G hG => hq G hG), ?_⟩
  intro G
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine zero set of a homogeneous ideal is closed under all scalars. -/
theorem cone_of_homogeneous (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K)) :
    ∀ q ∈ zeroLocus K I, ∀ t : K, t • q ∈ zeroLocus K I := by
  intro q hq t G hG
  change eval (t • q) G = 0
  calc
    _ = eval (t • q) (∑ n ∈ Finset.range (G.totalDegree + 1), homogeneousComponent n G) :=
      congrArg (eval (t • q)) (sum_homogeneousComponent G).symm
    _ = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero ?_
      intro n _
      have hz : eval q (homogeneousComponent n G) = 0 :=
        hq _ (homogeneousComponent_mem_of_mem hI hG n)
      rw [(homogeneousComponent_isHomogeneous n G).eval_smul, hz, mul_zero]

variable [Field E] [Algebra K E]

/-- Specialization does not involve a homomorphism out of the function field. -/
theorem relation_at (φ : A →ₐ[K] E) (hφ : Function.Injective φ)
    (a b c : A) {r : ℕ} (P : Fin r → MvPolynomial (Fin 2) K)
    (rel : φ a ^ r + ∑ i : Fin r, aeval ![φ b, φ c] (P i) * φ a ^ i.val = 0)
    (ψ : A →ₐ[K] K) :
    ψ a ^ r + ∑ i : Fin r, eval ![ψ b, ψ c] (P i) * ψ a ^ i.val = 0 := by
  have pulled : a ^ r + ∑ i : Fin r, aeval ![b, c] (P i) * a ^ i.val = 0 := by
    apply hφ
    simp only [map_add, map_pow, map_sum, map_mul, map_pair, map_zero]
    exact rel
  simpa only [map_add, map_pow, map_sum, map_mul, eval_pair, map_zero] using
    congrArg ψ pulled

/-- The function-field relation gives a homogeneous separating form of
exactly the same degree on the whole cone. -/
theorem exists_separator [Infinite K] (C : Set (ι → K))
    (cone : ∀ q ∈ C, ∀ t : K, t • q ∈ C) (p : ι → K)
    (a b c : MvPolynomial ι K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (hpa : eval p a ≠ 0) (hpb : eval p b = 0) (hpc : eval p c = 0)
    (ρ : MvPolynomial ι K →ₐ[K] A)
    (points : ∀ q ∈ C, ∃ ψ : A →ₐ[K] K, ∀ G, ψ (ρ G) = eval q G)
    (φ : A →ₐ[K] E) (hφ : Function.Injective φ)
    {r : ℕ} (P : Fin r → MvPolynomial (Fin 2) K)
    (rel : φ (ρ a) ^ r + ∑ i : Fin r,
      aeval ![φ (ρ b), φ (ρ c)] (P i) * φ (ρ a) ^ i.val = 0) :
    ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧ eval p F ≠ 0 ∧
      ∀ q ∈ C, eval q F = 0 := by
  apply GeomPencilHomogeneous.exists_separator C cone p a b c ha hb hc hpa hpb hpc P
  intro q hq
  obtain ⟨ψ, hψ⟩ := points q hq
  simpa only [hψ] using relation_at φ hφ (ρ a) (ρ b) (ρ c) P rel ψ

/-- Specialization to the homogeneous coordinate ring of a cone. -/
theorem quotient_separator [Infinite K] (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K)) (p : ι → K)
    (a b c : MvPolynomial ι K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (hc : c.IsHomogeneous 1)
    (hpa : eval p a ≠ 0) (hpb : eval p b = 0) (hpc : eval p c = 0)
    (φ : (MvPolynomial ι K ⧸ I) →ₐ[K] E) (hφ : Function.Injective φ)
    {r : ℕ} (P : Fin r → MvPolynomial (Fin 2) K)
    (rel : φ (Ideal.Quotient.mk I a) ^ r + ∑ i : Fin r,
      aeval ![φ (Ideal.Quotient.mk I b), φ (Ideal.Quotient.mk I c)] (P i) *
        φ (Ideal.Quotient.mk I a) ^ i.val = 0) :
    ∃ F : MvPolynomial ι K, F.IsHomogeneous r ∧ eval p F ≠ 0 ∧
      ∀ q ∈ zeroLocus K I, eval q F = 0 :=
  exists_separator (zeroLocus K I) (cone_of_homogeneous I hI) p a b c ha hb hc
    hpa hpb hpc (Ideal.Quotient.mkₐ K I) (quotient_points I) φ hφ P rel

end Q476.GeomPencilTransfer
