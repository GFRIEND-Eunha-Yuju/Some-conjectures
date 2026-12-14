import Q473.ModelBridge.GroundTori
import Q473.DepthBridge.GroundRepresented

/-! Integral homology of represented endomorphisms of a simple factor. -/

noncomputable section
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {L : Type} [Field L] [IsAlgClosed L] {ι : L →+* ℂ}

/-- The matrix is computed in the given torus coordinates and is independent
of the chosen morphism representing an endomorphism on closed points. -/
theorem simpleIntegralAction (T : GroundTori ι) (B : AbelianVariety L)
    (O : Subring (AddMonoid.End (B.sections (CMBasePoint L))))
    (he : ∀ r : O, ∃ f : GroundMap B B, f.app (CMBasePoint L) = r.val) :
    ∃ ρ : ↥O →+* Matrix (Fin (2 * B.dim)) (Fin (2 * B.dim)) ℤ,
      ∀ (f : GroundMap B B) (r : O), f.app (CMBasePoint L) = r.val → T.matrix f = ρ r := by
  change ∀ r : O, ∃ f : GroundMap B B, f.app (CMBasePoint L) = O.subtype r at he
  choose m hm using he
  have hz : m 0 = groundZero B B := by
    apply groundMap_ext
    rw [hm, map_zero]
    rfl
  have ho : m 1 = GroundMap.times B 1 := by
    apply groundMap_ext
    rw [hm, map_one]
    apply AddMonoidHom.ext
    intro x
    exact (one_smul ℕ x).symm
  have hp (r t : O) : m (r * t) = (m r).comp (m t) := by
    apply groundMap_ext
    rw [hm, map_mul, ← hm, ← hm]
    rfl
  let pair (r t : O) (b : Bool) := if b then m r else m t
  have ha (r t : O) : m (r + t) = groundSum (pair r t) := by
    apply groundMap_ext
    rw [hm, map_add, ← hm, ← hm]
    apply AddMonoidHom.ext
    intro x
    change _ + _ = ∑ b, (pair r t b).app (CMBasePoint L) x
    simp [pair]
  let ρ : ↥O →+* Matrix (Fin (2 * B.dim)) (Fin (2 * B.dim)) ℤ :=
    { toFun := fun r => T.matrix (m r)
      map_zero' := by rw [hz, T.matrix_zero]
      map_one' := by rw [ho, T.matrix_times, Matrix.diagonal_natCast, Nat.cast_one]
      map_mul' r t := by rw [hp, T.matrix_comp]
      map_add' r t := by
        rw [ha, T.matrix_sum]
        simp [pair] }
  refine ⟨ρ, fun f r hf => ?_⟩
  exact congrArg T.matrix (groundMap_ext f (m r) (hf.trans (hm r).symm))

/-- A nonzero element of the kernel would put a positive scalar matrix in it. -/
private theorem integral_of_matrix {R : Type} [Ring R] {k : ℕ} (hk : 0 < k)
    (ρ : R →+* Matrix (Fin k) (Fin k) ℤ)
    (hinv : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (y : R), 0 < n ∧ y * x = (n : R)) :
    Nontrivial R ∧ Module.Free ℤ R ∧ Module.Finite ℤ R := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hi : Function.Injective ρ := by
    apply (injective_iff_map_eq_zero ρ).mpr
    intro x hx
    by_contra hne
    obtain ⟨n, y, hn, hy⟩ := hinv x hne
    have h := congrArg ρ hy
    rw [map_mul, hx, mul_zero, map_natCast] at h
    exact (Nat.cast_ne_zero.mpr hn.ne') h.symm
  let f : R →ₗ[ℤ] Matrix (Fin k) (Fin k) ℤ := ρ.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := hi
  exact ⟨ρ.domain_nontrivial, Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm,
    Module.Finite.of_injective f hf⟩

/-- The order acts on the integral lattice of rank twice the dimension. -/
theorem simpleIntegral (T : GroundTori ι) (B : AbelianVariety L) (hd : 0 < B.dim)
    (O : Subring (AddMonoid.End (B.sections (CMBasePoint L))))
    (he : ∀ r : O, ∃ f : GroundMap B B, f.app (CMBasePoint L) = r.val)
    (hinv : ∀ x : O, x ≠ 0 → ∃ (n : ℕ) (y : O), 0 < n ∧ y * x = (n : ↥O)) :
    Nontrivial ↥O ∧ Module.Free ℤ ↥O ∧ Module.Finite ℤ ↥O ∧
      Nonempty (↥O →+* Matrix (Fin (2 * B.dim)) (Fin (2 * B.dim)) ℤ) := by
  obtain ⟨ρ, _⟩ := simpleIntegralAction T B O he
  obtain ⟨h, hfree, hfinite⟩ := integral_of_matrix (Nat.mul_pos (Nat.succ_pos 1) hd) ρ hinv
  exact ⟨h, hfree, hfinite, ⟨ρ⟩⟩

end Q473.ModelBridge
