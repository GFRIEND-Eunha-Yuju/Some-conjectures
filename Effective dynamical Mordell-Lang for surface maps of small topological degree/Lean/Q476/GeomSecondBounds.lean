import Q476.GeomPencilSpace

/-!
# Restricting a target Hilbert bound to the second coordinates

Products of n elements of the coordinate span have homogeneous representatives
of degree n. Evaluation factors through the coordinate quotient, so the
dimension bound for each degree survives restriction to the image curve.
-/

namespace Q476.GeomSecondBounds

open MvPolynomial GeomPencilSpace
open scoped Pointwise

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {d : ℕ}

/-- This uses exact degrees, including degree zero. -/
theorem pow_le_homogeneous (v : Fin d → E) (n : ℕ) :
    (Submodule.span L (Set.range v)) ^ n ≤
      (homogeneousSubmodule (Fin d) L n).map (aeval v).toLinearMap := by
  have first : Submodule.span L (Set.range v) ≤
      (homogeneousSubmodule (Fin d) L 1).map (aeval v).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_map.mpr ⟨X i, isHomogeneous_X L i, ?_⟩
    exact aeval_X (R := L) v i
  induction n with
  | zero =>
    rw [pow_zero]
    apply Submodule.one_le.mpr
    exact Submodule.mem_map.mpr ⟨1, isHomogeneous_one (Fin d) L,
      map_one (aeval v : MvPolynomial (Fin d) L →ₐ[L] E)⟩
  | succ n ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp (ih hx)
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp (first hy)
    change p.IsHomogeneous n at hp
    change q.IsHomogeneous 1 at hq
    exact Submodule.mem_map.mpr ⟨p * q, hp.mul hq,
      map_mul (aeval v : MvPolynomial (Fin d) L →ₐ[L] E) p q⟩

/-- Evaluation may have extra relations after passing to the second image. -/
theorem finrank_pow_le_piece (I : Ideal (MvPolynomial (Fin d) L)) (v : Fin d → E)
    (h : ∀ p ∈ I, aeval v p = 0) (n : ℕ) :
    Module.finrank L ↥((Submodule.span L (Set.range v)) ^ n) ≤
      Module.finrank L (piece I n) := by
  let φ := (Ideal.Quotient.liftₐ I (aeval v) h).toLinearMap
  have incl : (Submodule.span L (Set.range v)) ^ n ≤ (piece I n).map φ := by
    intro x hx
    obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp (pow_le_homogeneous (L := L) v n hx)
    refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I p, ?_, he⟩
    exact Submodule.mem_map.mpr ⟨p, hp, rfl⟩
  exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le φ (piece I n))

theorem finrank_pow_le (I : Ideal (MvPolynomial (Fin d) L)) (v : Fin d → E)
    (h : ∀ p ∈ I, aeval v p = 0) (Δ : ℝ)
    (upper : ∀ n : ℕ, (Module.finrank L (piece I n) : ℝ) ≤ Δ * n + Δ) (n : ℕ) :
    (Module.finrank L ↥((Submodule.span L (Set.range v)) ^ n) : ℝ) ≤ Δ * n + Δ := by
  have le : (Module.finrank L ↥((Submodule.span L (Set.range v)) ^ n) : ℝ) ≤
      Module.finrank L (piece I n) := Nat.cast_le.mpr (finrank_pow_le_piece I v h n)
  exact le.trans (upper n)

/-- The form cutting out the target vanishes together with the surface
equations. This is enough to apply the bound for the reduced section. -/
theorem finrank_pow_le_target (I : Ideal (MvPolynomial (Fin d) L)) (v : Fin d → E)
    (h : ∀ p ∈ I, aeval v p = 0) (F : MvPolynomial (Fin d) L) (hF : aeval v F = 0)
    (Δ : ℕ) (upper : ∀ n : ℕ,
      (Module.finrank L (piece (I ⊔ Ideal.span {F}).radical n) : ℝ) ≤ Δ * (n : ℝ) + Δ)
    (n : ℕ) :
    (Module.finrank L ↥((Submodule.span L (Set.range v)) ^ n) : ℝ) ≤ Δ * (n : ℝ) + Δ := by
  have ker : I ⊔ Ideal.span {F} ≤
      RingHom.ker (aeval v : MvPolynomial (Fin d) L →ₐ[L] E).toRingHom := by
    refine sup_le (fun p hp => h p hp) (Ideal.span_le.mpr ?_)
    intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact hF
  refine finrank_pow_le (I ⊔ Ideal.span {F}).radical v ?_ Δ upper n
  intro p hp
  obtain ⟨m, hm⟩ := hp
  have hz : aeval v (p ^ m) = 0 := ker hm
  rw [map_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

end Q476.GeomSecondBounds
