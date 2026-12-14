import Q473.ModelBridge.CentralSplit
import Q473.ModelBridge.DivisionEmbedding
import Q473.ModelBridge.PiImage

/-! Simultaneous splitting over all embeddings of the centre. -/

open scoped TensorProduct
namespace Q473.ModelBridge

/-- Every rational division algebra of finite dimension splits over an
algebraically closed field of characteristic zero into one matrix factor
per embedding of its centre. -/
theorem divisionSplit (D : Type) [DivisionRing D] [CharZero D] [FiniteDimensional ℚ D] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F D)
      (_ : FiniteDimensional F D) (s : ℕ), Module.finrank F D = s ^ 2 ∧
      ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L],
        Nonempty ((L ⊗[ℚ] D) ≃ₐ[L]
          (Fin (Module.finrank ℚ F) → Matrix (Fin s) (Fin s) L)) := by
  obtain ⟨F, field, number, alg, finite, hcentral⟩ := divisionCentre D
  obtain ⟨s, square, splits⟩ := centralSplit F D
  refine ⟨F, field, number, alg, finite, s, square, ?_⟩
  intro L _ _ _
  let σ : Fin (Module.finrank ℚ F) ≃ (F →ₐ[ℚ] L) :=
    (Fintype.equivFinOfCardEq (AlgHom.card ℚ F L)).symm
  choose g surj scalar using fun i =>
    divisionComponent F D L s (by intro _; exact splits L) (σ i)
  let f : (L ⊗[ℚ] D) →ₐ[L] (Fin (Module.finrank ℚ F) → Matrix (Fin s) (Fin s) L) :=
    AlgHom.pi g
  have h : Function.Surjective f := by
    apply surjective_pi_of_separates f surj
    intro i j hij
    exact divisionSeparate (σ.injective.ne hij) (g i) (g j) (scalar i) (scalar j)
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (divisionDimension F D L square)).mpr h
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, h⟩⟩

end Q473.ModelBridge
