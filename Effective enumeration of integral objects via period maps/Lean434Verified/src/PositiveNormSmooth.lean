import PositiveNFFinite
import PositiveNEAction
import PositiveReducedComplex

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

theorem smooth_open_data (W : SchFT ℂ) [AlgebraicGeometry.IsReduced W.X] :
    ∃ U : W.X.Opens, U = W.π.smoothLocus ∧ IsDominant U.ι ∧
      Smooth (U.ι ≫ W.π) ∧ QuasiCompact U.ι := by
  let U := W.π.smoothLocus
  refine ⟨U,rfl,?_,?_,?_⟩
  · constructor
    change Dense (Set.range U.ι)
    rw [U.range_ι]
    exact W.π.dense_smoothLocus_of_perfectField
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => x.property)
  · have : AlgebraicGeometry.IsNoetherian (Sp ℂ) := by
      change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of ℂ))
      infer_instance
    have := LocallyOfFiniteType.isLocallyNoetherian W.π
    have := QuasiCompact.compactSpace_of_compactSpace W.π
    have : AlgebraicGeometry.IsNoetherian W.X := by exact ⟨⟩
    infer_instance

#print axioms smooth_open_data
end
end Positive
