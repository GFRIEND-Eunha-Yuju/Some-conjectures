import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

/-- Use the field structure induced by the point itself. -/
theorem outside_iff_eval_ne_zero {K F : Type} [Field K] [Field F]
    {X : Scheme.{0}} {π : X ⟶ Sp K} (P : Patch π) (α : K) (p : Poly) (x : X.pt F) :
    x.support ∈ P.outside α p ↔
      x.support ∈ P.U ∧ p.eval ((π.pt x).toRingHom α) (P.coord x) ≠ 0 := by
  letI : Algebra K F := (π.pt x).toRingHom.toAlgebra
  exact P.mem_outside α p (x := x) (Sp.pt_toRingHom (π.pt x)).symm

#print axioms outside_iff_eval_ne_zero

end Q478.External
