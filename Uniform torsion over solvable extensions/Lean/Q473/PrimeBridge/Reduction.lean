import Mathlib
import Q473.Rank.IntegralAction
import Q473.Rank.Columns
import Q473.Limit.RankOne

namespace Q473.PrimeBridge

open Q473.Rank Q473.Limit

/-- Combining the output blocks after reduction modulo p agrees with
the restricted block action of the reduced coefficients on the reduced input. -/
theorem reduce_integral_action {p : ℕ} [Fact p.Prime] {N I σ L : Type}
    [Fintype N] [Fintype I] [Fintype σ] [Field L] [Algebra (ZMod p) L]
    (A : σ → Matrix N N ℤ) (c : I → I → σ → ℤ_[p]) (β : I → L)
    (x : I × N → ℤ_[p]) :
    combineBlocks (k := ZMod p) β
      (fun i => PadicInt.toZMod (integralBlockAction A (RingHom.id ℤ_[p]) c x i)) =
    restrictedBlockAction β
      (fun i j a b => linComb A (fun s => PadicInt.toZMod (c i j s)) a b)
      (fun i => PadicInt.toZMod (x i)) := by
  exact congrArg (combineBlocks (N := N) (k := ZMod p) β)
    (integralBlockAction_map A (PadicInt.toZMod (p := p)) c x).symm

end Q473.PrimeBridge
