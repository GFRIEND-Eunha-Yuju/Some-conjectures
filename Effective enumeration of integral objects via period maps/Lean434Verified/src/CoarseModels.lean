import ChartReduction
import CoarseAction
import ModelEstimate

/-! # A coarse open tested on geometric points

We use the actual Cartesian restriction of the normalized groupoid. The
coarse relation on this open is checked only over algebraically closed fields.
The action required by the search procedure is obtained by base change of
arrows. The logarithmic model tests are still required uniformly in the cover.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Hodge Q478.Twelve.PeriodFrames
open Positive Positive.PathGeneration Positive.TransportAdapter
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
variable {S S' Z : Scheme.{0}} {D : Atlas S} {R : Atlas S'}

/-- The open is only used to test the first point of a pair. No assumption
on the relation over its complement is necessary. -/
theorem coarse_range_of_geometric {T : Scheme.{0}} (v : T ⟶ R.U) (c : R.U ⟶ Z)
    (hover : R.s ≫ c = R.t ≫ c)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ Set.range v → x ≫ c = y ≫ c →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y)
    (z : ↥(pullback c c : Scheme.{0})) (hz : pullback.fst c c z ∈ Set.range v) :
    z ∈ Set.range (pullback.lift R.s R.t hover) := by
  let X := pullback c c
  let Ω := AlgebraicClosure (X.residueField z)
  let u : Spec (.of Ω) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) Ω)) ≫
    X.fromSpecResidueField z
  have hu : u default = z := Scheme.fromSpecResidueField_apply z
    (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) Ω)) default)
  obtain ⟨r,hs,ht⟩ := geo Ω (u ≫ pullback.fst c c) (u ≫ pullback.snd c c)
    (by change pullback.fst c c (u default) ∈ _; rwa [hu])
    (by rw [Category.assoc u, Category.assoc u, pullback.condition])
  have hr : r ≫ pullback.lift R.s R.t hover = u := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs]
    · rw [Category.assoc, pullback.lift_snd, ht]
  exact ⟨r default, (congrArg (fun a => a default) hr).trans hu⟩

/-- A Cartesian square on targets transports the action of the restricted
atlas back to the original atlas. Only commutation on sources is used. -/
theorem hasAction_of_cartesian_targets {Y B : Scheme.{0}} {g : Y ⟶ B}
    (k : R.U ⟶ D.U) (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t k)
    (src : R.s ≫ k = l ≫ D.s) {v : Y ⟶ R.U} (act : HasAction R v g) :
    HasAction D (v ≫ k) g := by
  obtain ⟨a,ha,hs⟩ := act
  let f := pullback.fst D.t (v ≫ k)
  let t := pullback.snd D.t (v ≫ k)
  have he : f ≫ D.t = (t ≫ v) ≫ k := by rw [Category.assoc]; exact pullback.condition
  let r := tgt.lift f (t ≫ v) he
  have hr : r ≫ R.t = t ≫ v := tgt.lift_snd ..
  let h := pullback.lift r t hr
  have hu : h ≫ pullback.snd R.t v = t := pullback.lift_snd ..
  have hv : h ≫ pullback.fst R.t v = r := pullback.lift_fst ..
  have hw : r ≫ l = f := tgt.lift_fst ..
  refine ⟨h ≫ a, ?_, ?_⟩
  · rw [Category.assoc, ha, ← Category.assoc, hu]
  · rw [Category.assoc, ← Category.assoc a, hs, Category.assoc, src,
      ← Category.assoc, hv, ← Category.assoc, hw]

open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {W N O T : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}

/-- Pass directly from a Cartesian coarse open, geometric orbit tests and
logarithmic model estimates to the input of the chart enumeration theorem. -/
theorem ChartData.of_cartesian_models (J : ComplexAtlas R) [IsAffine R.U]
    (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
    [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    (hd : 0 < topologicalKrullDim O.X)
    (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom] [Etale g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι) (d : N ⟶ J.obj)
    (dense : DenseRange (u ≫ d).hom)
    (k : R.U ⟶ D.U) (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t k)
    (src : R.s ≫ k = l ≫ D.s) (compat : (u ≫ d).hom ≫ k = (u ≫ p).hom ≫ a)
    (c : R.U ⟶ Z) (j : O.X ⟶ Z) [IsOpenImmersion j]
    (pb : IsPullback (u ≫ d).hom g.hom c j) (hover : R.s ≫ c = R.t ≫ c)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ Set.range (u ≫ d).hom → x ≫ c = y ≫ c →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y)
    {I G P V : Type} [Group G] [Countable G] [MulAction G P]
    [TopologicalSpace P] [Plots P] [T2Space P] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (A : I → Set J.obj.ratPt) (q : I → J.obj.ratPt → P) (i₀ : I)
    (hz : LocallyHolSeparated P) (ho : ∀ i, IsOpen (A i)) (hconn : ∀ i, IsConnected (A i))
    (hA : ∀ x, ∃ i, x ∈ A i) (hs : ∀ (k : G) (z : P), HolAt (fun y : P ↦ k • y) z)
    (hh : ∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y)
    (φ : O.ratPt → Quotient (MulAction.orbitRel G P))
    (lift : ∀ i (x : T.ratPt), (u ≫ d).pt x ∈ A i →
      Quotient.mk _ (q i ((u ≫ d).pt x)) = φ (g.pt x))
    (tests : ∀ (B : Window J.source J.target T.ratPt O.ratPt),
      B.obj = (u ≫ d).pt → B.base = g.pt →
      ∀ C : FrameCover G V (Commutant (J := J) G V A q i₀) A q
        J.source J.target J.identityPt J.composition, ModelTests B C.covering C.laws) :
    ChartData D p a U := by
  obtain ⟨act,B,hob,hba,op,respect⟩ := J.window_of_coarse (u ≫ d) g c j pb hover
    (coarse_range_of_geometric (u ≫ d).hom c hover geo)
  have ha := hasAction_of_cartesian_targets k l tgt src act
  rw [compat] at ha
  have pts (x : T.ratPt) : ∃ y, B.obj y = (u ≫ d).pt x ∧ B.base y = g.pt x :=
    ⟨x,congrFun hob x,congrFun hba x⟩
  exact ChartData.of_window_points J hn hd u g hu ha d dense B op respect pts A q i₀ hz ho hconn
    hA hs hh φ (by rw [hob,hba]; exact lift) (fun C => (tests B hob hba C).graded hd)

#print axioms coarse_range_of_geometric
#print axioms hasAction_of_cartesian_targets
#print axioms ChartData.of_cartesian_models
end Positive.Active
end
