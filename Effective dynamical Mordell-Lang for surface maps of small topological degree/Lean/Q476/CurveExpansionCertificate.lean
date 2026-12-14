import Q476.CurveExpansionSimple
import Q476.CurveRRKernel

/-! The expanding coordinate admits certificates involving only its
current value and its value after three steps. -/

namespace Q476.CurveExpansion

open AlgebraicCurve CurveRRKernel
open scoped IntermediateField

variable {L F : Type*} [Field L] [Field F] [Algebra L F]

private theorem transport (E : IntermediateField L F) (u v : E)
    {D N : ℕ} (p q : Fin D × Fin (N+1) → L)
    (nonzero : (∑ jt, q jt • (u ^ jt.1.val * v ^ jt.2.val)) ≠ 0)
    (eq : u ^ (4*N) * (∑ jt, q jt • (u ^ jt.1.val * v ^ jt.2.val)) =
      ∑ jt, p jt • (u ^ jt.1.val * v ^ jt.2.val)) :
    (∑ jt, q jt • ((u : F) ^ jt.1.val * (v : F) ^ jt.2.val)) ≠ 0 ∧
      (u : F) ^ (4*N) * (∑ jt, q jt • ((u : F) ^ jt.1.val * (v : F) ^ jt.2.val)) =
        ∑ jt, p jt • ((u : F) ^ jt.1.val * (v : F) ^ jt.2.val) := by
  have nz : E.val (∑ jt, q jt • (u ^ jt.1.val * v ^ jt.2.val)) ≠ 0 :=
    fun h => nonzero ((map_eq_zero_iff E.val E.val.injective).mp h)
  have mapped := congrArg E.val eq
  simp only [map_mul, map_pow, map_sum, map_smul, IntermediateField.coe_val] at nz mapped
  exact ⟨nz, mapped⟩

variable [IsAlgClosed L]

private theorem generated_certificate (u v : F) (hu : Transcendental L u)
    (hv : Transcendental L v)
    (generated : IntermediateField.adjoin L⟮v⟯ ({u} : Set F) = ⊤)
    (pu : 0 < Module.finrank L⟮u⟯ F)
    (gap : 4 * Module.finrank L⟮u⟯ F < Module.finrank L⟮v⟯ F) :
    ∃ D N : ℕ, 4*D+16 ≤ N ∧ ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (u ^ jt.1.val * v ^ jt.2.val)) ≠ 0 ∧
      u ^ (4*N) * (∑ jt, q jt • (u ^ jt.1.val * v ^ jt.2.val)) =
        ∑ jt, p jt • (u ^ jt.1.val * v ^ jt.2.val) := by
  have : FiniteDimensional L⟮u⟯ F := Module.finite_of_finrank_pos pu
  have : FiniteDimensional L⟮v⟯ F := Module.finite_of_finrank_pos (by omega)
  have : IsCurveOver L F := isCurveOver_of_isAlgClosed_of_transcendental u hu
  have deg := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    u hu (poles L u) (poles_apply L u)
  let D := Module.finrank L⟮v⟯ F
  have strict : 4 * Divisor.degree (poles L u) < (D : ℤ) := by
    rw [deg]
    exact_mod_cast gap
  have basis := power_basis u v generated
  obtain ⟨N₀, h⟩ := exists_ratio L u v (fun i : Fin D => u ^ i.val) strict
    (degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental v hv)
    (rectangle hv _ basis)
  obtain ⟨p, q, nz, eq⟩ := h (max N₀ (4*D+16)) (le_max_left _ _)
  exact ⟨D, max N₀ (4*D+16), le_max_right _ _, p, q, nz, eq⟩

set_option maxHeartbeats 600000 in
theorem pair_certificate (x y : F) (hx : Transcendental L x) (hy : Transcendental L y)
    (pos : 0 < Module.finrank L⟮x⟯ F)
    (large : 4 * Module.finrank L⟮x⟯ F < Module.finrank L⟮y⟯ F) :
    ∃ D N : ℕ, 4*D+16 ≤ N ∧ ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (x ^ jt.1.val * y ^ jt.2.val)) ≠ 0 ∧
      x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * y ^ jt.2.val)) =
        ∑ jt, p jt • (x ^ jt.1.val * y ^ jt.2.val) := by
  let E := IntermediateField.adjoin L ({x, y} : Set F)
  let u : E := ⟨x, IntermediateField.subset_adjoin L _ (by simp)⟩
  let v : E := ⟨y, IntermediateField.subset_adjoin L _ (by simp)⟩
  have hu : Transcendental L u := by
    intro h
    exact hx h.algebraMap
  have hv : Transcendental L v := by
    intro h
    exact hy h.algebraMap
  obtain ⟨pu, gap⟩ := subfield_growth E u v pos large
  obtain ⟨D, N, size, p, q, nz, eq⟩ :=
    generated_certificate u v hu hv (pair_generates E u v rfl) pu gap
  exact ⟨D, N, size, p, q, transport E u v p q nz eq⟩

variable [IsCurveOver L F] [Algebra.EssFiniteType L F]

theorem exists_coordinate {d : ℕ} (a : Fin d → F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤) :
    ∃ i, Transcendental L (a i) := by
  by_contra none
  obtain ⟨t, ht, _, _⟩ := IsCurveOver.exists_separating_transcendental (K := L) (F := F)
  have incl : IntermediateField.adjoin L (Set.range a) ≤ (⊥ : IntermediateField L F) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have alg : IsAlgebraic L (a i) := Classical.byContradiction fun h => none ⟨i, h⟩
    have : FiniteDimensional L L⟮a i⟯ := IntermediateField.adjoin.finiteDimensional alg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := L) (K := L⟮a i⟯)).surjective ⟨a i, IntermediateField.mem_adjoin_simple_self L (a i)⟩
    exact ⟨c, congrArg (fun z : L⟮a i⟯ => (z : F)) hc⟩
  rw [gen] at incl
  obtain ⟨c, hc⟩ := incl (show t ∈ (⊤ : IntermediateField L F) from IntermediateField.mem_top)
  change algebraMap L F c = t at hc
  rw [← hc] at ht
  exact ht (isAlgebraic_algebraMap c)

theorem third_certificate (σ : F →ₐ[L] F) (hs : ¬ Function.Surjective σ)
    (x : F) (hx : Transcendental L x) :
    ∃ D N : ℕ, 4*D+16 ≤ N ∧ ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val)) ≠ 0 ∧
      x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val)) =
        ∑ jt, p jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val) := by
  have : FiniteDimensional L⟮x⟯ F := finite_coordinate hx
  exact pair_certificate x _ hx (transcendental_image (σ ^ 3) hx) Module.finrank_pos
    (third_growth σ hs x hx)

theorem exists_certificate (σ : F →ₐ[L] F) (hs : ¬ Function.Surjective σ)
    (x : F) (hx : Transcendental L x) :
    ∃ k D N : ℕ, 0 < k ∧ 4*D+16 ≤ N ∧ ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val)) ≠ 0 ∧
      x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val)) =
        ∑ jt, p jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val) := by
  obtain ⟨D, N, h⟩ := third_certificate σ hs x hx
  exact ⟨3, D, N, by decide, h⟩

end Q476.CurveExpansion
