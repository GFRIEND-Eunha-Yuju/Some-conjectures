import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Deep.Et.Zar

open CategoryTheory Limits Function AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

private lemma retAdjSection {S T : Site} {A : CxSh S} {B : CxSh T}
    (u : B.Arrow A) {U : Sh T} {V : Sh S} (k : Sh.Piece u.base U V)
    (hk : ∀ p, Bijective (k.app p)) (h : Bijective ((u.onSection k).f 0)) :
    Bijective (((u.base.adjoint u rfl).onSection U).f 0) := by
  have e := (CxSh.Arrow.comp_onSection (u.base.counitCx A) (u.base.adjoint u rfl).arrow
    (.id U) k).symm.trans
      (CxSh.Arrow.onSection_congr (k' := k) (u.base.counit_adjoint u rfl)
        (fun _ _ _ => rfl))
  apply ((u.base.counit_onSection_bijective A k hk 0).of_comp_iff' _).mp
  rw [← e] at h
  exact h

private noncomputable abbrev retAdjPull {Y X : Scheme.{0}} (D : Type*) (f : Y ⟶ X) :
    LocallyConstant X D → LocallyConstant Y D :=
  LocallyConstant.comap ⟨f, f.continuous⟩

lemma retAdjBijective {Y X : Scheme.{0}} {f : Y ⟶ X} [QuasiCompact f]
    [QuasiSeparated f] (h : IntegralLLP f) (C : Cx) [Finite (C.E 0)]
    (p : (EtSite X).pt) :
    Bijective ((((EtSite.map f).adjoint (CxSh.Arrow.const (EtSite.map f) (.id C)) rfl).app p).f 0) := by
  refine CxSh.Hom.bijective_of_chart _ 0 (fun U => ?_) p
  refine retAdjSection (CxSh.Arrow.const (EtSite.map f) (.id C))
    (OverSite.squarePiece EtField.sp (U.isPullback f).toCommSq)
    (fun _ => OverPoint.Lift.map_bijective (U.isPullback f)) ?_
  have hb := h.base_change (U.isPullback f).flip
  have hl : Bijective (retAdjPull (C.E 0) (U.fst f)) := by
    refine ⟨fun a b e => hb.lc_injective (fun x => DFunLike.congr_fun e x), ?_⟩
    intro a
    obtain ⟨b, he⟩ := hb.lc_surjective a
    exact ⟨b, LocallyConstant.ext he⟩
  apply ((EtSite.constSecEquiv (K := C.E 0) U).bijective.of_comp_iff _).mp
  exact (EtSite.constSecEquiv (K := C.E 0) (U.pull f)).bijective.comp hl

end Positive
