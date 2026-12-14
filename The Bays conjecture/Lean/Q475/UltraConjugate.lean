import Mathlib
import Q475.GermAut
import Q475.ConjugateBridge

namespace Q475

variable {ι : Type} {n r : ℕ}

/-- The specialization to the ultraproduct used for lifting the exponent matrix.
The integer N allows a common denominator in the logarithm expansion. -/
theorem isAlgebraic_exponent_germ (U : Ultrafilter ι) (x : ι → ℂ)
    (y : Fin n → ι → ℂ) (β : Fin r → ℂ) (M : ι → Fin r → ℤ) (N : ℕ)
    (hy : ∀ i a, IsAlgebraic ℚ (y i a))
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (hM : ∀ a, (N : ℂ) * x a = ∑ j, β j * (M a j : ℂ))
    (hx : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i)))
      (germHom U x)) (j : Fin r) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i)))
      (germHom U (fun a => (M a j : ℂ))) := by
  let K := IntermediateField.adjoin ℂ (Set.range fun i => germHom U (y i))
  refine isAlgebraic_of_conjugate_sum (Set.range fun i => germHom U (y i))
    β (fun l => germHom U (fun a => (M a l : ℂ))) hβ ?_ ?_ j
  · intro σ
    refine ⟨germAut U σ, ?_, ?_, ?_⟩
    · intro z
      change germAut U σ (germHom U (fun _ => z)) = _
      rw [germAut_apply]
      rfl
    · intro l
      rw [germAut_apply]
      exact congrArg (germHom U) (funext fun a => map_intCast σ (M a l))
    · rintro _ ⟨i, rfl⟩
      rw [germAut_apply]
      apply congrArg (germHom U)
      funext a
      exact σ.commutes (⟨y i a, mem_algebraicClosure_iff.mpr (hy i a)⟩ :
        algebraicClosure ℚ ℂ)
  · have hs : (∑ l, algebraMap ℂ (Ultra U) (β l) *
          germHom U (fun a => (M a l : ℂ))) =
        algebraMap ℂ (Ultra U) (N : ℂ) * germHom U x := by
      simp only [← germHom_const, ← map_mul, ← map_sum]
      apply congrArg (germHom U)
      funext a
      simpa only [Finset.sum_apply, Pi.mul_apply] using (hM a).symm
    rw [hs]
    have hN : IsAlgebraic K (algebraMap ℂ (Ultra U) (N : ℂ)) :=
      isAlgebraic_algebraMap (A := Ultra U)
        (⟨algebraMap ℂ (Ultra U) (N : ℂ), K.algebraMap_mem _⟩ : K)
    exact hN.mul hx

end Q475
