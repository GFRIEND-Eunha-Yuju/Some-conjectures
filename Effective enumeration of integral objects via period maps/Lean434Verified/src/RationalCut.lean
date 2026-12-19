import Prescribed
import EmptyContact

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External
attribute [local instance] FieldOfDefinition.num
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1600000

theorem rational_cut :
    ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X → P.ε = 1 →
      (∀ y : P.Y.pt (AlgebraicClosure P.K), P.hKD.height y = P.hA.height y) →
      P.D.support = ⊥ →
      (∃ c : Solvers.Homogeneous P.π P.D.support, P.contact = Sum.inr c ∧ 1 ∈ c.equations) →
      ∀ N : ℕ, |(NumberField.discr P.K : ℝ)| ≤ N →
        ∃ e ∈ f (u, -1 - (N : ℤ)), ∃ p : Patch P.π,
        P.patches[e.1]? = some p ∧
        IsClosed (P.exception α p e.2) ∧ P.exception α p e.2 ≠ Set.univ ∧
        ∀ y : sp P.K ⟶ P.X, y ≫ P.π = 𝟙 _ →
          supp (spMap (algebraMap P.K (AlgebraicClosure P.K)) ≫ y) ∈ P.exception α p e.2 := by
  obtain ⟨f, hf, applySolver⟩ := prescribed_exclusion
  refine ⟨f, hf, ?_⟩
  rintro u P α hu hd heps heights empty ⟨c, hc, h1⟩ N hN
  obtain ⟨e, he, p, hp, hclosed, hproper, bound⟩ :=
    applySolver u P α hu hd heps heights N
  refine ⟨e, he, p, hp, hclosed, hproper, ?_⟩
  intro y hy
  let E : IntermediateField P.K (AlgebraicClosure P.K) := ⊥
  letI : NumberField E := NumberField.of_module_finite P.K E
  let x : AlgPt P.π := ⟨spMap (algebraMap P.K (AlgebraicClosure P.K)) ≫ y, by
    rw [Category.assoc, hy, Category.comp_id]⟩
  let F : FieldOfDefinition x := {
    F := E
    num := inferInstance
    finite := inferInstance
    desc := ⟨spMap (algebraMap P.K E) ≫ y, by rw [Category.assoc, hy, Category.comp_id]⟩
    extends_eq := by
      change spMap E.val.toRingHom ≫ spMap (algebraMap P.K E) ≫ y = _
      rw [← Category.assoc]
      exact congrArg (fun g => g ≫ y)
        (Sp.map_comp E.val.toRingHom (algebraMap P.K E)).symm
    minimal := fun _ _ _ => bot_le }
  apply bound x (by rw [empty]; exact fun h => h) F
  · change Module.finrank P.K E ≤ 1
    exact (IntermediateField.finrank_eq_one_iff.mpr rfl).le
  · rw [hc]
    exact empty_contact c h1 _
  · change |(NumberField.discr E : ℝ)| ≤ N
    rw [NumberField.discr_eq_discr_of_ringEquiv E
      (IntermediateField.botEquiv P.K (AlgebraicClosure P.K)).toRingEquiv]
    exact hN

#print axioms rational_cut
end Q478.External

