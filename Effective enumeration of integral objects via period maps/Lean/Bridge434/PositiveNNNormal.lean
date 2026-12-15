import PositiveNNGlue
import PositiveNNComp
import PositiveNNAffine
import PositiveNNSmooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem nn_affine_target {U W : Scheme.{0}} [IsAffine W]
    (π : W ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType π]
    (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j] [Smooth (j ≫ π)] :
    nnNormal j.normalization := by
  let P : ∀ T : Scheme.{0}, (T ⟶ W) → Prop :=
    fun _ a => ∀ [QuasiCompact a] [QuasiSeparated a], nnNormal a.normalization
  have hn : P U j := by
    refine nn_induction π P ?_ ?_ ?_ U j
    · intro T hempty a ha hq hs
      exact nn_empty a
    · intro T hint a ha hsm hq hs
      exact nn_affine a (nn_smooth_sections (a ≫ π))
    · intro T V D a ha i k hi hk hqi hqk e hV hD hq hs
      exact nn_split a i k e (@hV inferInstance inferInstance) (@hD inferInstance inferInstance)
  exact @hn inferInstance inferInstance

theorem nn_normalization {U W : Scheme.{0}}
    (π : W ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType π]
    (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j] [Smooth (j ≫ π)]
    (x : j.normalization) :
    IsDomain (j.normalization.Os x) ∧ IsIntegrallyClosed (j.normalization.Os x) := by
  suffices nnNormal j.normalization from this x
  apply nn_local j
  intro V hV
  haveI : IsAffine V := hV
  haveI : Smooth (pullback.snd j V.ι ≫ V.ι ≫ π) := by
    rw [← pullback.condition_assoc]
    infer_instance
  exact nn_affine_target (V.ι ≫ π) (pullback.snd j V.ι)

#print axioms nn_normalization
end Positive

