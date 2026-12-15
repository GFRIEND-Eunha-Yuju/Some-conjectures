import FieldJointTable
import FieldJointChartArrow
import FieldJointAffine

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta Q478.External
namespace ZeroJoin
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k n : ℕ}

theorem Chart.joint_adjoin (T : Chart D U A B d w k) :
    Algebra.adjoin ℤ (Set.range T.l) = ⊤ := by
  rw [Algebra.adjoin_int, T.generate]
  rfl

theorem Chart.joint_data (T : Chart D U A B d w k)
    (E : IntermediateField ℚ ℂ) [NumberField E]
    (z : Spec (CommRingCat.of qbar) ⟶ D.U)
    (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = z})
    (hx : ∀ j, (coord T.u z (T.l j) : ℂ) ∈ E)
    (hr : ∀ j a, (coord T.r (r j).val (T.P.val a) : ℂ) ∈ E) :
    ∃ φ : U →+* E, (∀ s, (φ s : ℂ) = (coord T.u z s : ℂ)) ∧
      z = jointBase E ≫ Spec.map (CommRingCat.ofHom φ) ≫ T.u.inv ∧
      ∀ j, ∃ v : Spec (CommRingCat.of E) ⟶ D.R, jointBase E ≫ v = (r j).val := by
  obtain ⟨φ, hφ⟩ := joint_affine E (coord T.u z) T.joint_adjoin
    (by rintro _ ⟨j, rfl⟩; exact hx j)
  have hj : jointBase E ≫ Spec.map (CommRingCat.ofHom φ) = z ≫ T.u.hom := by
    unfold jointBase jointMap
    rw [← Spec.map_comp, ← coord_spec T.u z]
    apply congrArg Spec.map
    ext s
    exact congrArg (fun x : qbar => (x : ℂ)) (DFunLike.congr_fun hφ s)
  have hz : z = jointBase E ≫ Spec.map (CommRingCat.ofHom φ) ≫ T.u.inv := by
    rw [← Category.assoc, hj, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨φ, fun s => congrArg (fun x : qbar => (x : ℂ)) (DFunLike.congr_fun hφ s), hz, ?_⟩
  intro j
  apply T.joint_arrow E (r j).val _ (hr j)
  intro σ
  rw [(r j).property, hz, ← Category.assoc]
  unfold jointBase jointMap
  rw [galois_match_base E σ]

#print axioms Chart.joint_data
end ZeroJoin

