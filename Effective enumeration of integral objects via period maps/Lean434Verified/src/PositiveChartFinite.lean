import FieldJointChart
import SplitSurj
import OAI.NumberTheory.Transcendence.Geo.Limit.Local

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

include T

theorem chart_lft : LocallyOfFiniteType (terminal.from D.U) := by
  classical
  have : Algebra.FiniteType ℤ U := by
    refine ⟨⟨(Set.finite_range T.l).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    exact T.joint_adjoin
  have := Tower.isFP_spec_finiteType U
  rw [terminal.hom_ext (terminal.from D.U)
    (T.u.hom ≫ terminal.from (Spec (CommRingCat.of U)))]
  infer_instance

theorem chart_qc : QuasiCompact D.t := T.qc

theorem chart_qs : QuasiSeparated D.t := by
  have h : D.t = T.r.hom ≫ Spec.map (CommRingCat.ofHom (pull T.r T.u D.t)) ≫ T.u.inv := by
    rw [pull_spec]
    simp
  rw [h]
  infer_instance

end Positive
