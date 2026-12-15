import PositiveReducedTarget
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

theorem realize_equations {K : Type} [Field K] (α : K) (q : EqProjective)
    (hh : ∀ p ∈ q.2.map (fun p => p.val α q.1), ∃ d, p.IsHomogeneous d)
    :
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp K) (_ : IsProper π) (_ : AlgebraicGeometry.IsReduced X)
      (e : ProjectiveEmbedding π), q.Encodes α e := by
  let Y := Sp K ⨯ PSpace (Fin q.1)
  let a : ProjectiveEmbedding (prod.fst : Y ⟶ Sp K) :=
    ⟨Fin q.1,q.1,Equiv.refl _,prod.snd,by rw [prod.lift_fst_snd]; infer_instance⟩
  let I := a.zeroIdeal (q.2.map fun p => p.val α q.1) hh
  let j := I.radical.subschemeι
  let π := j ≫ prod.fst
  have eq : prod.lift π (j ≫ prod.snd) = j := by
    apply prod.hom_ext <;> simp [π]
  let e : ProjectiveEmbedding π :=
    ⟨Fin q.1,q.1,Equiv.refl _,j ≫ prod.snd,by rw [eq]; unfold j; infer_instance⟩
  have hπ : IsProper π := by unfold π j; infer_instance
  refine ⟨_,π,hπ,reduced_target I,e,rfl,hh,?_⟩
  change (I.support : Set Y) = Set.range (prod.lift π (j ≫ prod.snd))
  rw [eq]
  unfold j
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_radical]

#print axioms realize_equations
end
end Positive

