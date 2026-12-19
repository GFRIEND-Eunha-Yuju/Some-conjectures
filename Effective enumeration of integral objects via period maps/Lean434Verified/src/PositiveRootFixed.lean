import PositiveRootUnique
import PositiveRootIntegral

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local Polynomial

namespace Q478.External
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 2000000
variable {p : Nat.Primes}

theorem positive_root_fixed (P : Polynomial (integers (Qpbar p)))
    (hu : IsUnit P.leadingCoeff) (hb : IsCoprime P P.derivative)
    (x : Qpbar p) (hx : aeval x P = 0) (g : GQp p) (hg : g ∈ inertia p)
    (hf : ∀ i, g (P.coeff i : Qpbar p) = (P.coeff i : Qpbar p)) : g x = x := by
  let y : integers (Qpbar p) := ⟨x, positive_root_integral P hu x hx⟩
  have hy : P.eval y = 0 := by
    apply Subtype.ext
    change algebraMap (integers (Qpbar p)) (Qpbar p) (P.eval y) = 0
    rw [← eval_map_apply, eval_map]
    exact hx
  have hP : P.map (inertiaMap g) = P := by
    apply Polynomial.ext
    intro i
    rw [coeff_map]
    apply Subtype.ext
    exact hf i
  have hz : P.eval (inertiaMap g y) = 0 := by
    rw [← hP, eval_map_apply, hy, map_zero]
  have he := positive_root_unique P hb (inertiaMap g y) y hz hy
    (DFunLike.congr_fun (inertiaMap_residue g hg) y)
  exact congrArg (fun z : integers (Qpbar p) => (z : Qpbar p)) he

#print axioms positive_root_fixed
end Q478.External
