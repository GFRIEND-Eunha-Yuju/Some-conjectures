import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib

open OAI.NumberTheory.Transcendence
open scoped Topology Filter

namespace Bridge434.Cech

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

theorem eventually_fix (K : IntermediateField ℚ ℂ) [NumberField K] (x : qbar) :
    ∀ᶠ σ : GK K in 𝓝 1, σ.val x = x := by
  have ho : IsOpen ((fun σ : GK K => σ.val) ⁻¹'
      (MulAction.stabilizer GQ x : Set GQ)) :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage continuous_subtype_val
  exact ho.mem_nhds (show (1 : GK K).val x = x from rfl)

end Bridge434.Cech
