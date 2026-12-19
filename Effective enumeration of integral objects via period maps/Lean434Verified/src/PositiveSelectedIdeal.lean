import PositiveDimensionTest
import PositiveRadicalTest

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External Bridge434.Jac OAI.NumberTheory.Vojta.Geometry
open scoped Classical Relations
namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def selectedIdeal {k : Type} [Field k] (α : k) (c : Coeff) (q : EqProjective) :
    Ideal (MvPolynomial (Fin q.1) k) :=
  Ideal.span {p | p ∈ (generate_selected.choose (c,q)).map (fun t => t.val α q.1)}

@[effect] theorem can_selected_ideal :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT c : Coeff, INPUT q : EqProjective,
      getE (selectedIdeal α c q)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  have hg := eff_iff_computable.mpr generate_selected.choose_spec.1
  eff_intro M _ hM α c q
  eff_have hp : getE (generate_selected.choose (c,q))
  · eff
  eff_have hv : getE ((generate_selected.choose (c,q)).map (fun t => t.val α q.1))
  · unfold Poly.val Coeff.eval
    eff
  unfold selectedIdeal
  eff

theorem selectedIdeal_eq {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k} {e : ProjectiveEmbedding π}
    {α : k} {c : Coeff} {ps : List Poly} (hc : c.Represents α)
    (hq : EqProjective.Encodes (e.n,ps) α e)
    (i : Fin e.n) (hi : patchIndex c (e.n,ps) = i.val) :
    selectedIdeal α c (e.n,ps) = (e.patch i).ideal :=
  (generate_selected.choose_spec.2 e α c (e.n,ps) hc hq).1 i hi

#print axioms can_selected_ideal
#print axioms selectedIdeal_eq
end
end Positive

