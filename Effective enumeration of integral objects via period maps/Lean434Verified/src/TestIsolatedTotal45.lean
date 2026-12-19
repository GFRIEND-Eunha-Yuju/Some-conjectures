import TestIsolatedScheme45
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

section SumAction
variable {X R Y : SchFT ℂ} {s t : R ⟶ X} {q : Y ⟶ X}
    (e : pullback s q ≅ pullback t q) (Z : Atlas (Sp ℂ)) {U V : Scheme.{0}}

/-- The graph of the actual isomorphism on the extended pullbacks. -/
def Acts (r : U ⟶ R.X ⨿ Z.R) (v v' : U ⟶ Y.X ⨿ Z.U) : Prop :=
  ∃ h : U ⟶ (pullback s q).X ⨿ Z.R,
    h ≫ coprod.map (pullback.fst s q).hom (𝟙 Z.R) = r ∧
    h ≫ coprod.map (pullback.snd s q).hom Z.s = v ∧
    h ≫ coprod.map e.hom.hom (𝟙 Z.R) ≫ coprod.map (pullback.snd t q).hom Z.t = v'

variable {e Z} {r : U ⟶ R.X ⨿ Z.R} {u v w : U ⟶ Y.X ⨿ Z.U}

theorem Acts.pre (h : Acts e Z r u v) (i : V ⟶ U) : Acts e Z (i ≫ r) (i ≫ u) (i ≫ v) := by
  obtain ⟨j,hj,hu,hv⟩ := h
  exact ⟨i ≫ j,by rw [Category.assoc,hj],by rw [Category.assoc,hu],by rw [Category.assoc,hv]⟩

theorem Acts.unique (h : Acts e Z r u v) (k : Acts e Z r u w) : v = w := by
  obtain ⟨i,hi,hu,rfl⟩ := h
  obtain ⟨j,hj,hv,rfl⟩ := k
  rw [(sum_square (SFT.pullback_hom s q) Z.s).hom_ext (hi.trans hj.symm) (hu.trans hv.symm)]

private theorem map_map {A B C D F G : Scheme.{0}} (a : A ⟶ B) (b : C ⟶ D)
    (f : B ⟶ F) (g : D ⟶ G) :
    coprod.map a b ≫ coprod.map f g = coprod.map (a ≫ f) (b ≫ g) := by
  apply coprod.hom_ext <;> simp

/-- On a split test the action is the original isomorphism together with
the unique lift of the second summand. -/
theorem acts_split (e : pullback s q ≅ pullback t q) (Z : Atlas (Sp ℂ)) (a : U ⟶ R.X)
    (x : U ⟶ Y.X) (hx : x ≫ q.hom = a ≫ s.hom) (b : V ⟶ Z.R) :
    Acts e Z (coprod.map a b) (coprod.map x (b ≫ Z.s)) (coprod.map (run e a x hx) (b ≫ Z.t)) := by
  refine ⟨coprod.map ((SFT.pullback_hom s q).lift a x hx.symm) b,?_,?_,?_⟩
  · rw [map_map,IsPullback.lift_fst,Category.comp_id]
  · rw [map_map,IsPullback.lift_snd]
  · rw [map_map,map_map,Category.id_comp]; rfl

/-- Any test, including one meeting both summands, is obtained by
precomposing the universal split test. -/
private theorem split_test {T : Scheme.{0}} {W : SchFT ℂ} (a : W ⟶ X) (b : T ⟶ Z.U)
    (p : U ⟶ W.X ⨿ T) (x : U ⟶ Y.X ⨿ Z.U)
    (hx : x ≫ coprod.map q.hom (𝟙 Z.U) = p ≫ coprod.map a.hom b) :
    ∃ i : U ⟶ (pullback a q).X ⨿ T,
      i ≫ coprod.map (pullback.fst a q).hom (𝟙 T) = p ∧ i ≫ coprod.map (pullback.snd a q).hom b = x :=
  ⟨(sum_square (SFT.pullback_hom a q) b).lift p x hx.symm,IsPullback.lift_fst ..,IsPullback.lift_snd ..⟩
end SumAction

section Laws
variable {Y : SchFT ℂ} {q : Y ⟶ model A.N.π} (Q : PairResolution E)
    (e : pullback (source E) q ≅ pullback (target E) q) (Z : Atlas (Sp ℂ))

/-- The total cocycle is an equation on the disjoint sum, not just two
claims about disjoint restrictions. `Acts.unique` identifies both results. -/
structure TotalLaws : Prop where
  unit : ∀ {U : Scheme.{0}} (p : U ⟶ (unitSpace E).X ⨿ Z.U) (x : U ⟶ Y.X ⨿ Z.U),
    x ≫ coprod.map q.hom (𝟙 Z.U) = p ≫ coprod.map ((unitArrow E).hom ≫ E.u) (𝟙 Z.U) →
    Acts e Z (p ≫ coprod.map (unitArrow E).hom Z.unit) x x
  comp : ∀ {U : Scheme.{0}} (p : U ⟶ Q.M.Y ⨿ pullback Z.t Z.s) (x : U ⟶ Y.X ⨿ Z.U),
    x ≫ coprod.map q.hom (𝟙 Z.U) = p ≫ coprod.map (Q.a.hom ≫ E.u) (pullback.fst Z.t Z.s ≫ Z.s) →
    ∃ y z : U ⟶ Y.X ⨿ Z.U, Acts e Z (p ≫ coprod.map Q.a.hom (pullback.fst Z.t Z.s)) x y ∧
      Acts e Z (p ≫ coprod.map Q.b.hom (pullback.snd Z.t Z.s)) y z ∧
      Acts e Z (p ≫ coprod.map Q.c.hom Z.mul) x z

variable {Q e} {he : e.hom ≫ pullback.fst (target E) q = pullback.fst (source E) q}

theorem total_laws (L : SchemeLaws Q e he) : TotalLaws Q e Z := by
  constructor
  · intro U p x hx
    let a := unitArrow E ≫ source E
    obtain ⟨i,rfl,rfl⟩ := split_test (Z := Z) a (𝟙 Z.U) p x hx
    let w := (pullback.fst a q).hom
    let v := (pullback.snd a q).hom
    have hv : v ≫ q.hom = (w ≫ (unitArrow E).hom) ≫ E.u := by
      rw [Category.assoc]; exact (SFT.pullback_hom a q).w.symm
    have hh := acts_split e Z _ v hv Z.unit
    rw [L.unit w v hv,Z.unit_s,Z.unit_t] at hh
    rw [Category.assoc,map_map,Category.id_comp]
    exact hh.pre i
  · intro U p x hx
    let a := Q.a ≫ source E
    obtain ⟨i,rfl,rfl⟩ := split_test (Z := Z) a (pullback.fst Z.t Z.s ≫ Z.s) p x hx
    let w := (pullback.fst a q).hom
    let v := (pullback.snd a q).hom
    have hv : v ≫ q.hom = (w ≫ Q.a.hom) ≫ E.u := by
      rw [Category.assoc]; exact (SFT.pullback_hom a q).w.symm
    have h₁ := acts_split e Z _ v hv (pullback.fst Z.t Z.s)
    have h₂ := acts_split e Z (w ≫ Q.b.hom) (run e _ v hv) ((run_target e he _ _ hv).trans (by
      rw [Category.assoc,Category.assoc]
      exact congrArg (w ≫ ·) (congrArg SFT.Hom.hom Q.triangles.1))) (pullback.snd Z.t Z.s)
    have h₃ := acts_split e Z (w ≫ Q.c.hom) v (hv.trans (by
      rw [Category.assoc,Category.assoc]
      exact congrArg (w ≫ ·) (congrArg SFT.Hom.hom Q.triangles.2.1.symm))) Z.mul
    rw [pullback.condition] at h₁
    rw [L.comp w v hv] at h₂
    rw [Z.mul_s,Z.mul_t] at h₃
    simp only [Category.assoc i,map_map,Category.id_comp]
    exact ⟨_,_,h₁.pre i,h₂.pre i,h₃.pre i⟩
end Laws

#print axioms total_laws
end Positive.TheoremSix.Isolated.Frame44
