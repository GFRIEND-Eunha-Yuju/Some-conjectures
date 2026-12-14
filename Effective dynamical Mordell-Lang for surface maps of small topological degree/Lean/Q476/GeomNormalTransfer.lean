import Q476.GeomAffine
import Q476.GeomGenericCone

namespace Q476.GeomNormalTransfer
open MvPolynomial
variable {L E : Type*} [Field L] [Field E] [Algebra L E] {d : ℕ}

theorem equiv (S : Set (Algo.NormalPoint L d)) (y : Fin d → E) (j : Fin d)
    (unit : y j = 1)
    (generic : ∀ (p : MvPolynomial (Fin d) L) (n : ℕ), p.IsHomogeneous n →
      (aeval y p = 0 ↔ ∀ z ∈ S, eval z.val p = 0)) :
    Nonempty (GeomAffine.Ring S j ≃ₐ[L] Algebra.adjoin L (Set.range y)) := by
  have ker : GeomAffine.ideal S j =
      RingHom.ker (aeval y : MvPolynomial (Fin d) L →ₐ[L] E).toRingHom := by
    ext p
    rw [GeomAffine.ideal, mem_vanishingIdeal_iff, RingHom.mem_ker]
    obtain ⟨n,q,hq,ev,ev'⟩ := GeomGenericCone.unit_form E j p
    change (∀ u ∈ GeomAffine.affine S j, aeval u p = 0) ↔ aeval y p = 0
    rw [← ev' y unit]
    constructor
    · intro h
      have vanish : aeval y (X j * q) = 0 := by
        apply (generic _ _ ((isHomogeneous_X L j).mul hq)).mpr
        intro z hz
        rw [map_mul, eval_X]
        by_cases hj : z.val j = 0
        · rw [hj, zero_mul]
        let u := (z.val j)⁻¹ • z.val
        have hu : u j = 1 := inv_mul_cancel₀ hj
        have hx : u ∈ GeomAffine.affine S j :=
          ⟨z, hz, hj, fun i => by simp [u,div_eq_mul_inv,mul_comm]⟩
        have hv : eval u q = 0 := by
          rw [ev u hu]
          simpa only [aeval_eq_eval] using h u hx
        unfold u at hv
        rw [hq.eval_smul, mul_eq_zero] at hv
        rw [hv.resolve_left (pow_ne_zero _ (inv_ne_zero hj)), mul_zero]
      simpa only [map_mul, aeval_X, unit, one_mul] using vanish
    · intro h u hu
      obtain ⟨z,hz,hj,he⟩ := hu
      have eq : u = (z.val j)⁻¹ • z.val := by
        funext i
        simp [he, div_eq_mul_inv, mul_comm]
      have unit' : u j = 1 := (he j).trans (div_self hj)
      rw [aeval_eq_eval, ← ev u unit', eq, hq.eval_smul,
        (generic q n hq).mp h z hz, mul_zero]
  unfold GeomAffine.Ring
  rw [ker, Algebra.adjoin_range_eq_range_aeval]
  have eq : RingHom.ker (aeval y : MvPolynomial (Fin d) L →ₐ[L] E).toRingHom =
      RingHom.ker (aeval y : MvPolynomial (Fin d) L →ₐ[L] E).rangeRestrict := by
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [eq]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective (aeval y : MvPolynomial (Fin d) L →ₐ[L] E).rangeRestrict_surjective⟩

theorem normal (S : Set (Algo.NormalPoint L d)) (normal : GeomAffine.Normal S)
    (y : Fin d → E) (j : Fin d) (unit : y j = 1) (hne : ∃ z ∈ S, z.val j ≠ 0)
    (generic : ∀ (p : MvPolynomial (Fin d) L) (n : ℕ), p.IsHomogeneous n →
      (aeval y p = 0 ↔ ∀ z ∈ S, eval z.val p = 0)) :
    IsIntegrallyClosed (Algebra.adjoin L (Set.range y)) := by
  letI := normal j hne
  obtain ⟨e⟩ := equiv S y j unit generic
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv

end Q476.GeomNormalTransfer


