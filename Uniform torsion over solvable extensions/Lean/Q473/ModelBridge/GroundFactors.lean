import Q473.ModelBridge.GroundTori
import Q473.ModelBridge.OrderModule
import Q473.ModelBridge.OrderAction
import Q473.DepthBridge.GroundRepresented

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K} {ι : AlgebraicClosure K →+* ℂ}

theorem factor_of_ground_tori (T : GroundTori ι) (X : SimpleData A) :
    ∃ E : T.homology.H X.B ≃ₗ[ℚ] X.V,
    ∀ (f : GroundMap X.B X.B) (r : X.O), f.app (CMBasePoint _) = X.act r → ∀ x,
      E (T.homology.map f x) = X.ι r • E x := by
  obtain ⟨ρ, hρ⟩ := rational_action_of_ground_maps X T.homology
    (fun r => exists_groundMap (X.act r) (X.represented r)) (fun f g => groundMap_ext f g)
  let : FiniteDimensional ℚ (T.homology.H X.B) :=
    inferInstanceAs (FiniteDimensional ℚ (Fin (2 * X.B.dim) → ℚ))
  have hd : Module.finrank ℚ (T.homology.H X.B) = 2 * X.B.dim := by
    change Module.finrank ℚ (Fin (2 * X.B.dim) → ℚ) = _
    simp
  obtain ⟨E, hE⟩ := order_module_equiv X ρ hd
  refine ⟨E, fun f r h x => ?_⟩
  rw [hρ f r h]
  exact hE r x

end Q473.ModelBridge
