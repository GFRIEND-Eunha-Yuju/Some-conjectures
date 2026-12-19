import TestBranch57Refine

/-! Invariance of both counts under refining the actual resolution. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Descent56
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading GenericQuotient
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

open Isolated Isolated.Normal46 Isolated.Normal50
open Positive.ResolutionFinite Positive.ResolutionArrows OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Geo Positive.PathGeneration.LocalSystem
open KltTopology KltGerm KltTransport KltFibre KltFibrePrime KltLocalFixed Klt56 KltDescent
open Q478.Discrepancy56
open private support_closed from TestPoint57
variable {A B T X I Z : Scheme.{0}}

/-- Base change on complex points identifies the same sheets. -/
def baseSheets {Y : Scheme.{0}} (q : Z ⟶ Y) (e : A ⟶ Y) (z : Z.pt ℂ) :
    (pullback.fst q e).An z ≃ e.An (q.pt z) := by
  let j := pullback.fst q e
  let m := pullback.snd q e
  have h : j ≫ q = m ≫ e := pullback.condition
  refine Equiv.ofBijective (fun w ↦ ⟨m.pt w.val, by
    rw [← Scheme.pt.pt_comp,← h,Scheme.pt.pt_comp,w.property]⟩) ⟨?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Scheme.pt.ext
    apply pullback.hom_ext
    · exact congrArg Scheme.pt.hom (a.property.trans b.property.symm)
    · exact congrArg Scheme.pt.hom (congrArg Subtype.val hab)
  · intro a
    let w := pullback.lift z.hom a.val.hom (congrArg Scheme.pt.hom a.property.symm)
    exact ⟨⟨⟨w⟩,Scheme.pt.ext (pullback.lift_fst ..)⟩,Subtype.ext (Scheme.pt.ext (pullback.lift_snd ..))⟩

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] [IsAffine X]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- The Stein count of a refined cover equals that of the original detector,
using connectedness only over the normalized base. -/
theorem modified_count [IsNoetherian B] (hp : P.Resolves i π p) (e : A ⟶ P.Y)
    [IsFinite e] [Etale e] (m : B ⟶ A) [IsProjective m] (bm : Birat m)
    (sm : Smooth (m ≫ e ≫ P.π)) (x : π.An s₀) :
    Nat.card (branches (m ≫ e ≫ p) x.val.support) = Nat.card (branches (e ≫ p) x.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨fr,_,_,hu,bu⟩ := detector_modification hp e
  let g := e ≫ p
  let v := m ≫ g.toNormalization
  let r := g.fromNormalization
  have : IsAffine g.normalization := isAffine_of_isAffineHom r
  have : IsProjective v := IsProjective.comp _ _
  have := IsProjective.isProper v
  have : Surjective v := (bm.comp bu).surjective
  have hv : v ≫ r = m ≫ e ≫ p := by
    unfold v r
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
  have sv : Smooth (v ≫ r ≫ π) := by
    rw [← Category.assoc,hv,Category.assoc,Category.assoc,hp.over]; exact sm
  rw [← hv,Nat.card_congr (steinBranches (e ≫ p) x.val.support)]
  apply branches_via v r _ (support_closed x)
  intro t
  obtain ⟨a,ha⟩ := (Point57.normalizationEquiv g x).surjective t
  have tt : (r ≫ π).pt a.val = s₀ := by rw [Scheme.pt.pt_comp,a.property,x.property]
  have hc : ConnectedSpace ↥(pullback v a.val.hom) :=
    (refined_fibre_sections hp e m bm sv ⟨a.val,tt⟩).1
  have hr := isPreconnected_range (pullback.fst v a.val.hom).continuous
  rw [Scheme.Pullback.range_fst, show range a.val.hom = {a.val.support} from
    Set.range_eq_singleton fun b ↦ congrArg a.val.hom (Subsingleton.elim b _),
    show a.val.support = t.val from congrArg Subtype.val ha] at hr
  exact hr

#print axioms baseSheets
#print axioms modified_count
end Positive.TheoremSix.Descent56
