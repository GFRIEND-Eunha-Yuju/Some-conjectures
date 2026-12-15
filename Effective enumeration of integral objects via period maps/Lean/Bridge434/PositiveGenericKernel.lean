import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
namespace Positive
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem generic_kernel {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} (P : Patch π) [Nonempty P.U] :
    letI := π.spFn.toAlgebra
    P.ideal = RingHom.ker (aeval (R := k) (P.ev X.ptFn)) := by
  letI := π.spFn.toAlgebra
  have hη : genericPoint X ∈ P.U :=
    ((genericPoint_spec X).mem_open_set_iff P.U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty P.U))
  ext p
  change P.substitution p = 0 ↔ aeval (P.ev X.ptFn) p = 0
  rw [← P.eval_ev (x := X.ptFn) π.pt_ptFn_sp p, X.eval_ptFn]
  have he : (X.germToFunctionField P.U).hom (P.substitution p) = X.atGen (P.eval p) :=
    P.corr_substitution p _ hη
  constructor
  · intro h
    rw [h, map_zero] at he
    exact he.symm
  · intro h
    apply X.germToFunctionField_injective P.U
    change (X.germToFunctionField P.U).hom (P.substitution p) =
      (X.germToFunctionField P.U).hom 0
    rw [map_zero]
    exact he.trans h

#print axioms generic_kernel
end Positive
