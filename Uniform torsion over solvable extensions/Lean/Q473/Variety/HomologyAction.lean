import Q473.Variety.IntegralAction

noncomputable section
namespace Q473.Variety
open Q473.Main Q473.ModelBridge Q473.PrimeBridge

private def matrixAsEnd (n : ℕ) :
    Matrix (Fin n) (Fin n) ℤ →+* Module.End ℤ (Fin n → ℤ) where
  toFun M := Matrix.toLin' M
  map_zero' := map_zero Matrix.toLin'
  map_add' M N := map_add Matrix.toLin' M N
  map_one' := by
    apply LinearMap.ext
    intro x
    change (1 : Matrix (Fin n) (Fin n) ℤ).mulVec x = x
    exact Matrix.one_mulVec x
  map_mul' M N := by
    apply LinearMap.ext
    intro x
    change (M * N).mulVec x = M.mulVec (N.mulVec x)
    exact (Matrix.mulVec_mulVec x M N).symm

private theorem matrixAsEnd_injective (n : ℕ) : Function.Injective (matrixAsEnd n) :=
  Matrix.toLin'.injective

theorem HasIntegralTorusAction.faithful {K : Type} [Field K] {A : AbelianVariety K}
    (h : HasIntegralTorusAction A) :
    ∃ ρ : ↥(geometricEndRing A) →+* Module.End ℤ (Fin (2*A.dim) → ℤ),
      Function.Injective ρ := by
  obtain ⟨_, _, M, hi, _⟩ := faithful_matrix_action h
  exact ⟨(matrixAsEnd _).comp M, (matrixAsEnd_injective _).comp hi⟩

theorem integralTorusAction_realises {g d : ℕ} {i : Member g d}
    (h : IntegralTorusAction i) :
    ∃ ρ : MemberOrder i →+* Module.End ℤ (Fin (2*i.variety.dim) → ℤ),
      Function.Injective ρ ∧ Nonempty (TorusAction i ρ) := by
  obtain ⟨ι, e, M, hi, hm⟩ := faithful_matrix_action h
  let ρ := (matrixAsEnd _).comp M
  let b := LinearEquiv.refl ℤ (Fin (2*i.variety.dim) → ℤ)
  refine ⟨ρ, (matrixAsEnd_injective _).comp hi, ⟨⟨ι, e, b, ?_⟩⟩⟩
  intro f x a
  have hm' : matrixAction ρ b f = M f := by
    change LinearMap.toMatrix' (Matrix.toLin' (M f)) = M f
    exact LinearMap.toMatrix'_toLin' (M f)
  rw [hm']
  exact hm f x a

end Q473.Variety
