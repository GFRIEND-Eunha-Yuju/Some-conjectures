import PositiveGenericKernel
import PositiveGenericZero
import PositiveInverseKernel

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
namespace Positive
set_option maxHeartbeats 1600000
theorem generic_radical_iff {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} (P : Patch π) [Nonempty P.U] (i : Fin P.n)
    (f : MvPolynomial (Option (Fin P.n)) k) :
    letI := π.spFn.toAlgebra
    f ∈ (P.ideal.map (rename some) + Ideal.span {MvPolynomial.X (some i) * MvPolynomial.X none - 1}).radical ↔
    (P.ev X.ptFn i ≠ 0 →
      aeval (fun j : Option (Fin P.n) => j.elim (P.ev X.ptFn i)⁻¹ (P.ev X.ptFn)) f = 0) := by
  letI := π.spFn.toAlgebra
  rw [generic_kernel P, inverse_kernel_iff]
  constructor
  · exact fun h => h _ (P.ev X.ptFn) (fun _ hp => hp)
  · intro h F _ _ v hv hi
    exact (generic_zero_iff (P.ev X.ptFn) i f).mp h F v (v i)⁻¹ hv (mul_inv_cancel₀ hi)

#print axioms generic_radical_iff
end Positive
