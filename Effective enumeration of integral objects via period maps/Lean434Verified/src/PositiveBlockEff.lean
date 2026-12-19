import PositiveGlueTestEff

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta Q478.External
open scoped Classical Relations
namespace Positive
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def BlockTest {k : Type} [Field k] {n : ℕ} (α : k) (I : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) (ps : List (List Poly)) : Prop :=
  ∃ p ∈ ps, GlueExists I t (fun j : Fin p.length => (p.get j).val α n)

@[effect] theorem semi_block_test :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n : ℕ, INPUT α : M, INPUT I : Ideal (MvPolynomial (Fin n) M),
      INPUT t : ℕ, INPUT ps : List (List Poly), semi (BlockTest α I t ps)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro M _ hM n α I t ps
  unfold BlockTest
  eff_apply can_semi_list_exists
  · eff
  eff_intro p hp
  eff_have hv : getE (fun j : Fin p.length => (p.get j).val α n)
  · unfold Poly.val Coeff.eval
    eff
  eff_apply semi_glue_exists M n p.length I t (fun j : Fin p.length => (p.get j).val α n)
  all_goals eff

#print axioms semi_block_test
end
end Positive
