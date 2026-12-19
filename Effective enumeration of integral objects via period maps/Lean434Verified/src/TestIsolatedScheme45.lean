import TestIsolatedNerve45
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp}
    {E : A.Arrows}

open CategoryTheory.Limits Positive.ResolutionArrows Part.Arrows

section Evaluation
variable {X R Y : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X}
    (e : pullback s q ≅ pullback t q) (he : e.hom ≫ pullback.fst t q = pullback.fst s q)
    {U V : Scheme.{0}}

/-- Evaluation of the actual algebraic comparison. No complex structure or
reducedness on the test scheme is required. -/
def run (r : U ⟶ R.X) (y : U ⟶ Y.X) (hy : y ≫ q.hom = r ≫ s.hom) : U ⟶ Y.X :=
  (SFT.pullback_hom s q).lift r y hy.symm ≫ e.hom.hom ≫ (pullback.snd t q).hom

include he in
theorem run_target (r : U ⟶ R.X) (y : U ⟶ Y.X) (hy : y ≫ q.hom = r ≫ s.hom) :
    run e r y hy ≫ q.hom = r ≫ t.hom := by
  have h : e.hom.hom ≫ (pullback.snd t q).hom ≫ q.hom = (pullback.fst s q).hom ≫ t.hom := by
    rw [← SFT.comp_hom,← pullback.condition,← SFT.comp_hom,← Category.assoc,he,SFT.comp_hom]
  rw [run,Category.assoc,Category.assoc,h,← Category.assoc,IsPullback.lift_fst]

theorem pre_run (i : V ⟶ U) (r : U ⟶ R.X) (y : U ⟶ Y.X) (hy : y ≫ q.hom = r ≫ s.hom) :
    i ≫ run e r y hy = run e (i ≫ r) (i ≫ y) (by simp only [Category.assoc,hy]) := by
  unfold run
  rw [← Category.assoc]
  congr 1
  apply (SFT.pullback_hom s q).hom_ext <;>
    simp only [Category.assoc,IsPullback.lift_fst,IsPullback.lift_snd]

variable {N : Nerve s t} {act : R.ratPt → Y.ratPt → Y.ratPt} [Etale q.hom] [IsSeparated q.hom]
    (laws : ArrowLaws44 N q act)
    (eg : ∀ x : (pullback s q).ratPt, (pullback.snd t q).pt (e.hom.pt x) =
      act ((pullback.fst s q).pt x) ((pullback.snd s q).pt x))

include he eg in
theorem run_lift {W : SchFT ℂ} (r : W ⟶ R) (y : W ⟶ Y) (h : y ≫ q = r ≫ s) :
    run e r.hom y.hom (congrArg SFT.Hom.hom h) = (laws.lift r y h).hom := by
  rw [← iso_on_tests laws e he eg r y h,SFT.comp_hom,SFT.comp_hom,run]
  congr 1
  apply (SFT.pullback_hom s q).hom_ext
  · rw [IsPullback.lift_fst,← SFT.comp_hom,pullback.lift_fst]
  · rw [IsPullback.lift_snd,← SFT.comp_hom,pullback.lift_snd]
end Evaluation

section Scheme
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π}
    (Q : PairResolution E) (e : pullback (source E) q ≅ pullback (target E) q)
    (he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q)

/-- The scheme equations over the full unit base change and the projective,
surjective modification of the scheme of composable pairs. -/
structure SchemeLaws : Prop where
  unit : ∀ {U : Scheme.{0}} (w : U ⟶ (unitSpace E).X) (v : U ⟶ Y.X)
    (hv : v ≫ q.hom = (w ≫ (unitArrow E).hom) ≫ E.u), run e (w ≫ (unitArrow E).hom) v hv = v
  comp : ∀ {U : Scheme.{0}} (w : U ⟶ Q.M.Y) (v : U ⟶ Y.X)
    (hv : v ≫ q.hom = (w ≫ Q.a.hom) ≫ E.u),
    run e (w ≫ Q.b.hom) (run e (w ≫ Q.a.hom) v hv)
      ((run_target e he _ _ _).trans (by
        rw [Category.assoc,Category.assoc]
        exact congrArg (w ≫ ·) (congrArg SFT.Hom.hom Q.triangles.1))) =
    run e (w ≫ Q.c.hom) v (hv.trans (by
      rw [Category.assoc,Category.assoc]
      exact congrArg (w ≫ ·) (congrArg SFT.Hom.hom Q.triangles.2.1.symm)))

variable [Etale q.hom] [IsSeparated q.hom]
    {act : (model E.T.π).ratPt → Y.ratPt → Y.ratPt} (laws : ArrowLaws44 (nerve E) q act)
    (eg : ∀ x : (pullback (source E) q).ratPt, (pullback.snd (target E) q).pt (e.hom.pt x) =
      act ((pullback.fst (source E) q).pt x) ((pullback.snd (source E) q).pt x))

include laws eg in
/-- Prove the identities on the two universal pullbacks in `SchFT ℂ`, then
use their underlying cartesian squares to base change to arbitrary schemes. -/
theorem scheme_laws : SchemeLaws Q e he := by
  constructor
  · intro U w v hv
    let r := unitArrow E
    let f := pullback.fst (r ≫ source E) q
    let g := pullback.snd (r ≫ source E) q
    have h : g ≫ q = (f ≫ r) ≫ source E := by rw [Category.assoc]; exact pullback.condition.symm
    have eq := laws.lift_unit (f ≫ r) g h (fun x ↦ by rw [SFT.pt_comp]; exact is_unit E _)
      (by rw [Category.assoc,Category.assoc,show r ≫ target E = _ from unit_endpoint E])
    have hh := (run_lift e he laws eg (f ≫ r) g h).trans (congrArg SFT.Hom.hom eq)
    let j := (SFT.pullback_hom (r ≫ source E) q).lift w v (by rw [SFT.comp_hom,← Category.assoc]; exact hv.symm)
    have jf : j ≫ f.hom = w := IsPullback.lift_fst ..
    have jg : j ≫ g.hom = v := IsPullback.lift_snd ..
    simpa only [pre_run,SFT.comp_hom,← Category.assoc j,jf,jg] using congrArg (j ≫ ·) hh
  · intro U w v hv
    let f := pullback.fst (Q.a ≫ source E) q
    let g := pullback.snd (Q.a ≫ source E) q
    have h : g ≫ q = (f ≫ Q.a) ≫ source E := by rw [Category.assoc]; exact pullback.condition.symm
    obtain ⟨m,l,t⟩ := Q.triangles
    have eq := laws.lift_comp (f ≫ Q.a) (f ≫ Q.b) (f ≫ Q.c) g h
      (by rw [Category.assoc,Category.assoc,m]) (by rw [Category.assoc,Category.assoc,l])
      (by rw [Category.assoc,Category.assoc,t]) (by
        intro x
        obtain ⟨z,ha,hb,hc,_⟩ := Q.in_graph (f.pt x)
        rw [SFT.pt_comp,SFT.pt_comp,SFT.pt_comp]
        exact ⟨z,ha,hb,hc⟩)
    have hh := congrArg SFT.Hom.hom eq
    simp only [← run_lift e he laws eg] at hh
    let j := (SFT.pullback_hom (Q.a ≫ source E) q).lift w v (by rw [SFT.comp_hom,← Category.assoc]; exact hv.symm)
    have jf : j ≫ f.hom = w := IsPullback.lift_fst ..
    have jg : j ≫ g.hom = v := IsPullback.lift_snd ..
    simpa only [pre_run,SFT.comp_hom,← Category.assoc j,jf,jg] using congrArg (j ≫ ·) hh
end Scheme

#print axioms scheme_laws
end Positive.TheoremSix.Isolated.Frame44
