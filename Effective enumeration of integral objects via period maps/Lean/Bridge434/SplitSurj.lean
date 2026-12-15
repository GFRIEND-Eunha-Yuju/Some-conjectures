import SplitRows
import CechChart
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}
  {M : IntermediateField ℚ ℂ} [NumberField M]
  {x : Spec (CommRingCat.of M) ⟶ D.U}
  {z : Spec (CommRingCat.of qbar) ⟶ D.U} {n : ℕ}

theorem split_surj (r : Fin n ≃ {a : Spec (CommRingCat.of qbar) ⟶ D.R // a ≫ D.t = z})
    (e : Fin n ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})
    (hx : jointBase M ≫ x = z)
    (he : ∀ j, jointBase M ≫ (e j).val = (r j).val)
    (u : Spec (CommRingCat.of qbar) ⟶ D.R)
    (hu : u ≫ D.t = jointBase M ≫ x) :
    ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = x},
      jointBase M ≫ t.val = u := by
  obtain ⟨j,hj⟩ := r.surjective ⟨u,hu.trans hx⟩
  exact ⟨e j,(he j).trans (congrArg Subtype.val hj)⟩

theorem Chart.qc {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) : QuasiCompact D.t := by
  have h : D.t = T.r.hom ≫ Spec.map (CommRingCat.ofHom (pull T.r T.u D.t)) ≫ T.u.inv := by
    rw [pull_spec]
    simp
  rw [h]
  infer_instance

#print axioms split_surj
#print axioms Chart.qc
end
end ZeroJoin
