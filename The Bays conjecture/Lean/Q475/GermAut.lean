import Mathlib
import Q475.Ultra

open Filter

noncomputable section
namespace Q475

variable {ι : Type} (U : Ultrafilter ι) (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ)

/-- Apply a field automorphism to the values of representatives of germs. -/
def germAut : Ultra U ≃+* Ultra U where
  toFun := Germ.map σ
  invFun := Germ.map σ.symm
  left_inv x := by
    refine Germ.inductionOn x fun f => ?_
    change germHom U (fun i => σ.symm (σ (f i))) = germHom U f
    simp only [AlgEquiv.symm_apply_apply]
  right_inv x := by
    refine Germ.inductionOn x fun f => ?_
    change germHom U (fun i => σ (σ.symm (f i))) = germHom U f
    simp only [AlgEquiv.apply_symm_apply]
  map_mul' x y := by
    refine Germ.inductionOn₂ x y fun f g => ?_
    change germHom U (fun i => σ (f i * g i)) =
      germHom U (fun i => σ (f i) * σ (g i))
    simp only [map_mul]
  map_add' x y := by
    refine Germ.inductionOn₂ x y fun f g => ?_
    change germHom U (fun i => σ (f i + g i)) =
      germHom U (fun i => σ (f i) + σ (g i))
    simp only [map_add]

theorem germAut_apply (f : ι → ℂ) :
    germAut U σ (germHom U f) = germHom U (fun i => σ (f i)) := rfl

end Q475
