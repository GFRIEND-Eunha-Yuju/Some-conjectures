import Q476.GeomIterateRank
import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental

/-! Growth of the pole degree under a nonsurjective function field embedding.
The rectangular family of sections uses the same basis for every truncation. -/

namespace Q476.CurveExpansion

open AlgebraicCurve
open scoped IntermediateField

variable {L F : Type*} [Field L] [Field F] [Algebra L F]

theorem transcendental_image (σ : F →ₐ[L] F) {x : F} (hx : Transcendental L x) :
    Transcendental L (σ x) := by
  apply transcendental_iff_injective.mpr
  intro p q h
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply] at h
  exact (transcendental_iff_injective.mp hx) (σ.injective h)

theorem rank_iterate (σ : F →ₐ[L] F) (x : F) (k : ℕ) :
    Module.finrank L⟮(σ ^ k) x⟯ F =
      Module.finrank L⟮x⟯ F * Module.finrank σ.fieldRange F ^ k := by
  have h := GeomIterateRank.finrank_map (σ ^ k) L⟮x⟯
  rw [IntermediateField.adjoin_map, Set.image_singleton,
    GeomIterateRank.finrank_pow σ rfl] at h
  exact h

private theorem independent_powers {z : F} (hz : Transcendental L z) :
    LinearIndependent L (fun i : ℕ => z ^ i) := by
  have h := (Polynomial.basisMonomials L).linearIndependent.map'
    (Polynomial.aeval (R := L) z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hz))
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, Polynomial.coe_basisMonomials,
    Polynomial.aeval_monomial, map_one, one_mul] using h

private theorem restrict_rectangle {y : F} {D : ℕ} (b : Fin D → F)
    (independent : LinearIndependent L (fun p : ℕ × Fin D => y ^ p.1 * b p.2)) (N : ℕ) :
    LinearIndependent L (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val) := by
  have inj : Function.Injective (fun p : Fin D × Fin (N+1) => (p.2.val, p.1)) := by
    intro p q h
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    exact Prod.ext h.2 h.1
  have eq : (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val) =
      (fun jt : Fin D × Fin (N+1) => y ^ jt.2.val * b jt.1) := funext fun _ => mul_comm _ _
  rw [eq]
  exact independent.comp _ inj

set_option maxHeartbeats 600000 in
theorem rectangle {y : F} (hy : Transcendental L y) {D : ℕ}
    (b : Fin D → F) (hb : LinearIndependent L⟮y⟯ b) (N : ℕ) :
    LinearIndependent L (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val) := by
  let z : L⟮y⟯ := ⟨y, IntermediateField.mem_adjoin_simple_self L y⟩
  have hz : Transcendental L z := by
    intro h
    exact hy h.algebraMap
  have h := linearIndependent_pow_mul (K := L) (E := L⟮y⟯) (F := F)
    (x := z) (u := b) (independent_powers hz) hb
  rw [show algebraMap L⟮y⟯ F z = y from rfl] at h
  exact restrict_rectangle b h N

variable [IsAlgClosed L] [IsCurveOver L F] [Algebra.EssFiniteType L F]

theorem finite_coordinate {x : F} (hx : Transcendental L x) :
    FiniteDimensional L⟮x⟯ F := by
  obtain ⟨t, _, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := L) (F := F)
  have : FiniteDimensional L⟮t⟯ F := finite
  exact finiteDimensional_adjoin_of_transcendental t hx

theorem degree_lower (σ : F →ₐ[L] F) (hs : ¬ Function.Surjective σ)
    (x : F) (hx : Transcendental L x) : 2 ≤ Module.finrank σ.fieldRange F := by
  have : FiniteDimensional L⟮σ x⟯ F := finite_coordinate (transcendental_image σ hx)
  have positive : 0 < Module.finrank L⟮σ x⟯ F := Module.finrank_pos
  have eq := GeomIterateRank.finrank_map σ L⟮x⟯
  rw [IntermediateField.adjoin_map, Set.image_singleton] at eq
  rw [eq] at positive
  have nonzero : Module.finrank σ.fieldRange F ≠ 0 := by
    intro h
    rw [h, mul_zero] at positive
    exact lt_irrefl _ positive
  have ne : Module.finrank σ.fieldRange F ≠ 1 := by
    intro h
    exact hs (AlgHom.fieldRange_eq_top.mp (IntermediateField.finrank_eq_one_iff_eq_top.mp h))
  omega

theorem exists_basis (σ : F →ₐ[L] F) (hs : ¬ Function.Surjective σ)
    (x : F) (hx : Transcendental L x) (M : ℤ) :
    ∃ k D : ℕ, 0 < k ∧ M < (D : ℤ) ∧
      (∀ P : Divisor L F, (∀ v, P v = max 0 (-v.ord ((σ ^ k) x))) → Divisor.degree P = D) ∧
      ∃ b : Fin D → F, ∀ N : ℕ, LinearIndependent L
        (fun jt : Fin D × Fin (N+1) => b jt.1 * ((σ ^ k) x) ^ jt.2.val) := by
  have : FiniteDimensional L⟮x⟯ F := finite_coordinate hx
  have pos : 0 < Module.finrank L⟮x⟯ F := Module.finrank_pos
  have grows (n : ℕ) : n + 1 ≤ Module.finrank σ.fieldRange F ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact le_trans (show n.succ + 1 ≤ (n + 1) * 2 by omega)
        (Nat.mul_le_mul ih (degree_lower σ hs x hx))
  let k := M.toNat + 1
  have hy := transcendental_image (σ ^ k) hx
  have : FiniteDimensional L⟮(σ ^ k) x⟯ F := finite_coordinate hy
  refine ⟨k, Module.finrank L⟮(σ ^ k) x⟯ F, Nat.succ_pos _, ?_, ?_, ?_⟩
  · rw [rank_iterate]
    have h := (grows k).trans (Nat.le_mul_of_pos_left _ pos)
    unfold k at h ⊢
    omega
  · exact degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental _ hy
  · let b := Module.finBasis L⟮(σ ^ k) x⟯ F
    exact ⟨b, rectangle hy b b.linearIndependent⟩

end Q476.CurveExpansion
