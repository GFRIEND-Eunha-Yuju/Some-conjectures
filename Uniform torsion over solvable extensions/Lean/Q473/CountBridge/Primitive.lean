import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

namespace Q473.CountBridge

/-- Present a finite separable extension by a monic separable polynomial of its degree. -/
theorem exists_primitive_presentation (k L : Type*) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    ∃ f : Polynomial k, f.Monic ∧ f.Separable ∧ f.natDegree = Module.finrank k L ∧
      Nonempty (AdjoinRoot f ≃ₐ[k] L) := by
  let b := Field.powerBasisOfFiniteOfSeparable k L
  refine ⟨minpoly k b.gen, minpoly.monic b.isIntegral_gen,
    Algebra.IsSeparable.isSeparable k b.gen, b.natDegree_minpoly.trans b.finrank.symm, ?_⟩
  exact ⟨AdjoinRoot.equiv' (minpoly k b.gen) b
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (minpoly.aeval _ _)⟩

end Q473.CountBridge
