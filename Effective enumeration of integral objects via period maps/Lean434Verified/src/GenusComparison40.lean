import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.Log.Comparison
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Katz.AbsBC
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent

/-! # Algebraic and holomorphic global one-forms over the complex numbers -/

open AlgebraicGeometry Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry

namespace GenusComparison40

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

/- The pinned build has `Katz.AbsBC` and `Log.Comparison`, but not `Log.HolBC`.
   This is the trivial-log stalk argument of `Geo/Log/HolBC.lean`, localized here. -/
section Stalk
open Diff Prelog HolRing CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]
  [Algebra ℂ A] [Algebra ℂ B] [HolRing A] [HolRing B]

private lemma leftInverseOmega (g : HolRing.Hom A B) (h : HolRing.Hom B A)
    (hg : LeftInverse h g) :
    LeftInverse (allows_hol h (trivHom (triv A) _)).omegaMap
      (allows_hol g (trivHom (triv B) _)).omegaMap := by
  let : RingHomCompTriple g.toAlgHom.toRingHom h.toAlgHom.toRingHom (RingHom.id A) :=
    ⟨RingHom.ext hg⟩
  have e : (allows_hol h (trivHom (triv A) _)).omegaMap.comp
      (allows_hol g (trivHom (triv B) _)).omegaMap = (LinearMap.id : _ →ₗ[A] _) := by
    refine triv_ext fun x ↦ ?_
    rw [LinearMap.comp_apply, Allows.omegaMap_dx, Allows.omegaMap_dx, LinearMap.id_apply]
    exact congrArg _ (hg x)
  exact DFunLike.congr_fun e

private lemma holTrivBC (g : HolRing.Hom A B) (hg : Bijective g) :
    (hol (triv A)).OmegaBC (hol (triv B)) (trivHom _ g.toAlgHom.toRingHom) := by
  let e := AlgEquiv.ofBijective g.toAlgHom hg
  have eg (x : B) : g (e.symm x) = x := e.apply_symm_apply x
  let h : HolRing.Hom B A :=
    { toAlgHom := e.symm
      value' x := (g.value_apply (e.symm x)).symm.trans (by rw [eg])
      op' f v := by
        change e.symm (HolRing.op f v) = HolRing.op f (fun i ↦ e.symm (v i))
        exact hg.1 (by simp only [g.map_op, eg]) }
  refine ⟨allows_hol g _, IsBC.of_bijective _ hg.2 ?_⟩
  exact ⟨(leftInverseOmega g h e.symm_apply_apply).injective,
    (leftInverseOmega h g eg).surjective⟩

private lemma plottedBC {X S : Scheme.{0}} {π : X ⟶ S} {s : S.pt ℂ}
    [Smooth π] (x : π.An s) :
    (Diff.over (triv (X.Os x.1.support)) (π.mapOs x.1.support)).OmegaBC
      (hol (triv (HolOs x))) (trivHom _ ((π.anHolMap s).stalk x)) :=
  (holTrivBC (π.anHolOs x) (π.bijective_anHolOs x)).comp
    (OmegaBC.anOs x (φ := trivHom _ _) (.of_trivial _ (fun _ ↦ isUnit_one.map (π.anOs x))
      (by intro; exact isUnit_one)))

end Stalk

variable (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π]

/-- Ordinary differentials base-change to the sheaf of holomorphic differentials. -/
theorem subsingleton_holOmega (h : Subsingleton (cotangent Y.π).Sections) :
    Subsingleton (holDiff Y.ratPt).omega.Sections := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  let a := Geo.compareMap cxPt Y
  let v : ModSh.Map (Y.π.anHolMap cxPt) (cotangent Y.π) (holDiff Y.ratPt).omega :=
    a.allows.omegaMap
  have stalkBC (x : Y.ratPt) :
      ((cotangent.family Y.π).diff.stalk x.val.support).OmegaBC ((holDiff Y.ratPt).stalk x)
        ((PrelogSh.unitsMap (Y.π.anHolMap cxPt)).stalk x) :=
    .of_strict_image (plottedBC x) (PrelogSh.unitsMap_strict (Y.π.anHolMap cxPt) x)
      (a.allows x) (fun _ ↦ False.elim)
  have hv : v.IsBC := fun x ↦ (stalkBC x).bc
  have hM : (cotangent Y.π).VB :=
    (cotangent.family Y.π).vb_of_strict (LogSch.unitsMap_strict Y.π) (inferInstanceAs (Smooth Y.π))
  have bc := (comparison Y cxPt).sections v hM.fp hv
  let := Module.compHom (cotangent Y.π).Sections Y.π.spSections
  let := Module.compHom (holDiff Y.ratPt).omega.Sections (HolSheaf Y.ratPt).holScalar
  exact (bc.surjective (by rw [cxPt, Sp.toRingHom_pt]; exact surjective_id)).subsingleton

/-- Algebraic vanishing implies vanishing of the actual degree-one term of `holDiff`. -/
theorem subsingleton_holDiff_one (h : Subsingleton (cotangent Y.π).Sections) :
    Subsingleton ((holDiff Y.ratPt).cdga.cx.term 1).Sections := by
  let := subsingleton_holOmega Y h
  let e := (holDiff Y.ratPt).gen
  change Subsingleton ((holDiff Y.ratPt).piece 1).Sections
  refine ⟨fun s t ↦ ?_⟩
  have eq := Subsingleton.elim (e.symm.toHom.sections s) (e.symm.toHom.sections t)
  ext x u
  exact (e.symm x).injective (congrArg (fun v ↦ v x u) eq)

end GenusComparison40
