import PositiveNormOpen
import PositiveShrinkChain
import PositiveNormAction

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

variable {U W X : Scheme.{0}}
theorem norm_patch (j : U ⟶ W) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (f : X ⟶ j.normalization) [Etale f]
    (hf : Set.range (f ≫ j.fromNormalization) ⊆ Set.range j) :
    Etale (f ≫ j.fromNormalization) ∧
    IsIso (pullback.snd j.fromNormalization (f ≫ j.fromNormalization)) := by
  let r := IsOpenImmersion.lift j (f ≫ j.fromNormalization) hf
  have hr : r ≫ j = f ≫ j.fromNormalization := IsOpenImmersion.lift_fac .. 
  have hi := norm_open j
  let k := pullback.lift f r hr.symm
  have hk : k ≫ pullback.fst j.fromNormalization j = f := pullback.lift_fst .. 
  have hs : k ≫ pullback.snd j.fromNormalization j = r := pullback.lift_snd ..
  have he : Etale k := by
    have : Etale (k ≫ pullback.fst j.fromNormalization j) := hk.symm ▸ ‹Etale f›
    exact Etale.of_comp k (pullback.fst j.fromNormalization j)
  rw [← hr]
  refine ⟨?_,shrink_snd_iso r hi⟩
  rw [← hs]
  infer_instance

#print axioms norm_patch
end
end Positive
