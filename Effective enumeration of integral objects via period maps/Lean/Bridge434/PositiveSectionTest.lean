import PositiveSelectedIdeal
import PositiveEquationFixed
import PositiveBlockRegular
import PositiveConnectedRule

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External Bridge434.Jac
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

def SectionTest : TargetRule := fun _ _ α c _ q =>
  BlockTest α (selectedIdeal α c q) (equationFixed (c,q)).2.2.1 (equationFixed (c,q)).2.2.2

theorem section_test_task : Can (RuleTask SectionTest) := by
  have he := eff_iff_computable.mpr equationFixed_computable
  unfold RuleTask
  eff_intro M _ hM α c hc r q
  eff_have hf : getE (equationFixed (c,q))
  · eff
  unfold SectionTest
  eff_apply semi_block_test M q.1 α (selectedIdeal α c q)
    (equationFixed (c,q)).2.2.1 (equationFixed (c,q)).2.2.2
  all_goals eff

theorem section_test_iff {M : IntermediateField ℚ ℂ} [NumberField M]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp M} [IsProper π] [Smooth π]
    {e : ProjectiveEmbedding π} {α : M} {c : Coeff} {q : EqProjective}
    (hc : c.Represents α) (hq : q.Encodes α e) (r : ℕ) :
    SectionTest M α c r q ↔ HasSection π := by
  obtain ⟨n,ps⟩ := q
  have he : n = e.n := hq.1
  subst n
  obtain ⟨i,hi,hu⟩ := patchIndex_correct hc hq
  haveI : Nonempty (e.patch i).U := by simpa using hu
  unfold SectionTest
  rw [selectedIdeal_eq hc hq i hi]
  exact block_test_iff (equationFixed_valid hc hq) i hi

theorem section_test_sound : SectionRule SectionTest := by
  intro M _ α c r q hc ht X π _ _ _ e hq _
  exact (section_test_iff hc hq r).mp ht

#print axioms section_test_task
#print axioms section_test_iff
#print axioms section_test_sound
end
end Positive
