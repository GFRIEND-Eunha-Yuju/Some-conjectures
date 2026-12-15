import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External
attribute [local instance] FieldOfDefinition.num
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000

theorem prescribed_exclusion :
    ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X → P.ε = 1 →
      (∀ y : P.Y.pt (AlgebraicClosure P.K), P.hKD.height y = P.hA.height y) →
      ∀ N : ℕ, ∃ e ∈ f (u, -1 - (N : ℤ)), ∃ p : Patch P.π,
        P.patches[e.1]? = some p ∧
        IsClosed (P.exception α p e.2) ∧ P.exception α p e.2 ≠ Set.univ ∧
        ∀ (x : AlgPt P.π), supp x.val ∉ P.D.support →
        ∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ 1 →
          P.contact.count ⟨F.desc.val⟩ = 0 →
          |(NumberField.discr F.F : ℝ)| ≤ N →
          supp x.val ∈ P.exception α p e.2 := by
  obtain ⟨f, hf, solve⟩ := Solvers.prescribed_correct
  refine ⟨f, hf, ?_⟩
  intro u P α hu hd heps heights N
  obtain ⟨e, he, p, hp, closed, proper, correct⟩ :=
    solve u P α hu hd (-1 - (N : ℤ))
  refine ⟨e, he, p, hp, closed, proper, ?_⟩
  intro x hx F hdeg hcount hdisc
  by_contra outside
  obtain ⟨⟨y, hy, _⟩, bound⟩ :=
    correct x outside hx F (hdeg.trans P.degree_pos)
  have h := bound y hy
  rw [hcount, heights y, heps, Rat.cast_one, one_mul, zero_add,
    Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  have hp' : 0 < |(NumberField.discr F.F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F.F)
  have hd' : (1 : ℝ) ≤ Module.finrank ℚ F.F :=
    by exact_mod_cast (show 1 ≤ Module.finrank ℚ F.F from Module.finrank_pos)
  have small : normalizedLogDiscriminant F.F ≤ (N : ℝ) := by
    unfold normalizedLogDiscriminant
    apply (div_le_iff₀ (zero_lt_one.trans_le hd')).mpr
    exact (Real.log_le_sub_one_of_pos hp').trans
      (((sub_le_self _ zero_le_one).trans hdisc).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg N) hd'))
  linarith only [h, small]

#print axioms prescribed_exclusion
end Q478.External

