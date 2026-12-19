import ImmersedPolarized
import PolarizedMetric

/-! # The polarized metric on an immersed quotient window

The form is evaluated directly on the intrinsic tangent of the quotient,
using the ambient trace pairing and the actual period differential.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Twelve.PeriodFrames
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open Q478.Twelve.PolarizedMetric
open scoped TensorProduct ComplexConjugate
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open ImmersedPolarized
attribute [local instance] ImmersedPatch.immersed FinitePatch.smT FinitePatch.sm
  FinitePatch.et FinitePatch.inc FinitePatch.onto FinitePatch.ne
variable {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n : ℕ}

namespace ImmersedMetric
open Positive.HodgeAdapter

/-- Realize the entire endomorphism space as a centralizer. This avoids
choosing any monodromy representation or frame on a quotient sheet. -/
private def allEnd (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    Module.End ℂ V ≃ₗ[ℂ] commutant (∅ : Set (Module.End ℂ V)) where
  toFun a := ⟨a, by intro g hg; exact False.elim hg⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def traceForm (M : Model V) := centralForm M (allEnd V)

open scoped ComplexOrder
section Linear
variable {T : Type} [AddCommGroup T] [Module ℂ T]
  {a : T →ₗ[ℂ] Module.End ℂ V}

def form (M : Model V) (a : T →ₗ[ℂ] Module.End ℂ V) : T →ₗ⋆[ℂ] Module.Dual ℂ T :=
  gradient (traceForm M) a

theorem form_apply (u v : T) : form M a u v =
    -LinearMap.trace ℂ V ((adj M (a u)).comp (a v)) := rfl

/-- The metric is Hermitian positive definite, identifies the tangent with
its dual antilinearly, and has strictly positive volume in every frame. -/
structure Regular (m : T →ₗ⋆[ℂ] Module.Dual ℂ T) : Prop where
  symm : m.IsSymm
  bijective : Function.Bijective m
  pos : ∀ u : T, u ≠ 0 → 0 < (m u u).re
  volume : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (β : Module.Basis ι ℂ T),
    (gram m β).PosDef ∧ 0 < (gram m β).det.re ∧ (gram m β).det ≠ 0

variable (A : Flag M) (ha : ∀ u, OfDegree A (-1) (a u))
include ha

theorem form_ker : LinearMap.ker (form M a) = LinearMap.ker a := by
  have hp := central_polarizes A (allEnd V) (fun _ hg ↦ False.elim hg)
  exact gradient_ker hp ha


theorem regular_iff : Regular (form M a) ↔ Function.Injective a := by
  constructor
  · intro h
    rw [← LinearMap.ker_eq_bot, ← form_ker A ha, LinearMap.ker_eq_bot]
    exact h.bijective.1
  · intro hi
    let := FiniteDimensional.of_injective a hi
    have hp := central_polarizes A (allEnd V) (fun _ hg ↦ False.elim hg)
    have hs : (form M a).IsSymm := gradient_symm hp
    have hpos (u : T) (hu : u ≠ 0) : 0 < (form M a u u).re :=
      (gradient_pos_iff hp ha u).mpr fun e ↦ hu (hi (e.trans (map_zero _).symm))
    refine ⟨hs, gradient_bijective hp ha hi, hpos, ?_⟩
    intro ι _ _ β
    have h := gram_posDef _ β hs hpos
    exact ⟨h, (Complex.pos_iff.mp h.det_pos).1, ne_of_gt h.det_pos⟩

end Linear

/-- The block projection itself lands in degree -1, before imposing
horizontality to identify it with the filtration derivative. -/
theorem graded_degree (A : Flag M) (w : Tg A) : OfDegree A (-1) (graded A w) := by
  intro p v hv
  change (∑ i : M.steps, (A.Q (i.val - 1)).toLinearMap.comp
    ((graphD A w i).toLinearMap.comp (A.Q i.val).toLinearMap)) v ∈ A.grade (p + -1)
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  change A.Q (i.val - 1) (graphD A w i (A.Q i.val v)) ∈ _
  by_cases he : i.val = p
  · rw [he, ← sub_eq_add_neg]
    exact A.Q_mem _ _
  · rw [Q_on_grade A _ hv, ite_eq_right he, map_zero, map_zero]
    exact zero_mem _

variable {X : Type} [TopologicalSpace X] [Plots X]

def intrinsic (q : X → Flag M) (x : X) := form M (differential q x)

theorem intrinsic_ker (q : X → Flag M) (x : X) :
    LinearMap.ker (intrinsic q x) = LinearMap.ker (differential q x) :=
  form_ker (q x) fun u ↦ graded_degree _ (dHol q x u)

theorem intrinsic_regular_iff (q : X → Flag M) (x : X) :
    Regular (intrinsic q x) ↔ Function.Injective (differential q x) :=
  regular_iff (q x) fun u ↦ graded_degree _ (dHol q x u)

/-- The intrinsic form in smooth coordinates is literally the pullback of
minus the trace form by the degree -1 Higgs operator. -/
theorem intrinsic_chart {q : X → Flag M} {c : Chart X (Cn n)} {z : Cn n}
    (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ (q (c.symm w)).fil) z) (u v : Cn n) :
    intrinsic q (c.symm z) (dHol c.symm z ((tgModel z).symm u))
      (dHol c.symm z ((tgModel z).symm v)) = form M (lowering (q ∘ c.symm) z) u v := by
  unfold intrinsic
  rw [form_apply, differential_chart hz hq hh, differential_chart hz hq hh]
  rfl

theorem chart_regular_iff {q : X → Flag M} {c : Chart X (Cn n)} {z : Cn n}
    (hz : z ∈ c.target) (hq : HolAt q (c.symm z))
    (hh : Horizontal (fun w ↦ (q (c.symm w)).fil) z) :
    Regular (intrinsic q (c.symm z)) ↔ Regular (form M (lowering (q ∘ c.symm) z)) := by
  rw [intrinsic_regular_iff, injective_differential_iff hz hq hh,
    regular_iff ((q ∘ c.symm) z) (lowering_degree (q ∘ c.symm) z)]

open Q478.Twelve.PolarizedFrames Q478.Twelve.PolarizedDetection in
/-- Compatibility with the stalk metric, independent of the frame used to
read the real local system. -/
theorem metric_eq_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W G Y Z B : Type} [AddCommGroup W] [Module ℝ W] [Group G] [MulAction G Y]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (D : Datum b G Y M)
    {L : Q478.Twelve.PeriodLocal.Model E G Y Z B} {S : Set E} (P : Patches L S)
    [CompleteSpace E] [CompleteSpace Z] [Countable G]
    (i x : S) (hx : x ∈ P.U i) (h : Horizontal (original D P i) x.val) :
    metric D P i x hx = form M (lowering (flags D P i) x.val) := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact metric_trace D P i x hx h u v

end ImmersedMetric

open ImmersedMetric
namespace ImmersedPatch
variable (I : ImmersedPatch J₀) {b : J₀.obj.ratPt}

/-- The ambient period metric restricted to the actual quotient tangent
via the immersion and the inverse étale tangent isomorphism. -/
def ambientMetric (L : LiftGerm (Flag M) b) (x : I.patch.T.ratPt) :=
  form M ((differential L.extend ((I.patch.v ≫ I.f).pt x)).comp (I.tangentLift x))

theorem ambientMetric_regular_iff (L : LiftGerm (Flag M) b) (x : I.patch.T.ratPt) :
    Regular (I.ambientMetric L x) ↔ Function.Injective
      ((differential L.extend ((I.patch.v ≫ I.f).pt x)).comp (I.tangentLift x)) :=
  regular_iff (L.extend ((I.patch.v ≫ I.f).pt x)) fun u ↦
    graded_degree _ (dHol L.extend _ (I.tangentLift x u))

/-- No selected family of frames is needed for this branch-local statement. -/
theorem ambientMetric_open_dense (L : LiftGerm (Flag M) b) (hh : L.BranchHorizontal) :
    let A := (I.patch.v ≫ I.f).pt ⁻¹' L.dom
    let good := {x | x ∈ A ∧ Regular (I.ambientMetric L x)}
    IsOpen good ∧ A ⊆ closure good := by
  simp only [ambientMetric_regular_iff]
  exact I.polarized_tangentLift_open_dense L hh

variable {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  (F : SelectedFrame G H L I.f I.patch)

/-- Every point of the open dense polarized locus admits an actual sheet
on which the ambient restriction computes the positive definite metric. -/
theorem metric_sheet {y : I.patch.O.ratPt} (hy : y ∈ I.polarizedLocus F) :
    ∃ (i : I.J.obj.ratPt) (c : Chart I.patch.T.ratPt I.patch.O.ratPt),
      y ∈ c.target ∧ ⇑c = I.patch.g.pt ∧ c.source ⊆ I.patch.v.pt ⁻¹' F.A i ∧
      let q := F.q i ∘ I.patch.v.pt ∘ c.symm
      (∀ z ∈ c.target, HolAt q z ∧ Quotient.mk _ (q z) = F.period z ∧
        Regular (intrinsic q z)) ∧ ChartHorizontal c.target q ∧
      ∀ x ∈ c.source, intrinsic q (I.patch.g.pt x) = I.ambientMetric (L (I.f.pt i)) x := by
  obtain ⟨i,c,hc,he,hs,hq,hh,hd⟩ := hy
  refine ⟨i,c,hc,he,hs,?_,hh,?_⟩
  · intro z hz
    obtain ⟨hm,hp,hi⟩ := hq z hz
    exact ⟨hm,hp,(intrinsic_regular_iff _ _).mpr hi⟩
  · intro x hx
    unfold intrinsic ambientMetric
    rw [hd x hx]

end ImmersedPatch

open Positive.HodgeAdapter Positive.PeriodDifferential
open Q478.Hodge.PeriodTransport Q478.Twelve.PolarizedHiggs
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume Positive.Active.Higgs

namespace ImmersedMetric

/-- An analytic test with just one section. The section exists for any
chosen subgroup of the pointwise stabilizer of the filtration germ. -/
theorem exists_regular_jet {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {q : Cn n → Flag M} {z : Cn n}
    {K : Set (Module.End ℂ V)} (e : W ≃ₗ[ℂ] commutant K)
    (hh : Horizontal (fun y ↦ (q y).fil) z)
    (hk : K ⊆ germFixing M (fun y ↦ (q y).fil) z)
    (hr : Regular (form M (lowering q z))) :
    ∃ s : Cn n → W, IsSection (fun y ↦ centralFil e (q y).fil) z 0 s ∧
      e (s z) = (Q478.Twelve.PolarizedHiggs.degreeVector hk).val ∧
      (∀ u, (jet e hk 0 s u).val = lowering q z u) ∧
      Function.Injective (jet e hk 0 s) := by
  obtain ⟨s,hs,he⟩ := exists_lift e hh hk (Q478.Twelve.PolarizedHiggs.degreeVector hk)
  have h := degree_jet e hh hk hs he
  refine ⟨s,hs,he,h,?_⟩
  intro u v huv
  apply (regular_iff (q z) (lowering_degree q z)).mp hr
  rw [← h, ← h, huv]

end ImmersedMetric

namespace ImmersedPatch
attribute [local instance] FinitePatch.irr
variable (I : ImmersedPatch J₀) {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  (F : SelectedFrame G H L I.f I.patch)

/-- Coordinates on the actual open, with the dimension of any chosen
smooth integral compactification. A single regular point suffices. -/
theorem regular_coordinates {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X]
    (j : I.patch.O ⟶ T) [IsOpenImmersion j.hom] {y : I.patch.O.ratPt}
    (hy : y ∈ I.polarizedLocus F) :
    ∃ (i : I.J.obj.ratPt) (c : Chart I.patch.T.ratPt I.patch.O.ratPt)
      (d : Chart I.patch.O.ratPt (Cn (dim T.X))) (z : Cn (dim T.X)),
      y ∈ c.target ∧ ⇑c = I.patch.g.pt ∧ c.source ⊆ I.patch.v.pt ⁻¹' F.A i ∧
      z ∈ d.target ∧ d.symm z = y ∧
      let q := F.q i ∘ I.patch.v.pt ∘ c.symm
      HolAt q (d.symm z) ∧ Quotient.mk _ (q (d.symm z)) = F.period y ∧
      Horizontal (fun w ↦ (q (d.symm w)).fil) z ∧
      Regular (form M (lowering (q ∘ d.symm) z)) := by
  obtain ⟨i,c,hc,he,hs,hq,hh,_⟩ := I.metric_sheet F hy
  have hd : T.π.rdim (j.pt y).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (j.pt y).val.support]
    simp
  have h := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (j.pt y)
  rw [hd] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,hbj⟩ := (j.hom.holIsoAt_an j.over y).exists_chart
  let d := b.trans a
  have hdy : y ∈ d.source := by
    rw [RegChart.trans_source, hbj]
    exact ⟨hb,ha⟩
  have hz := d.map_source hdy
  have hy' : d.symm (d y) ∈ c.target := by rwa [d.left_inv hdy]
  obtain ⟨ho,hp,hr⟩ := hq _ hy'
  have hhor := hh d _ hz hy'
  refine ⟨i,c,d,d y,hc,he,hs,hz,d.left_inv hdy,ho,?_,hhor,
    (chart_regular_iff hz ho hhor).mp hr⟩
  exact hp.trans (congrArg F.period (d.left_inv hdy))

end ImmersedPatch

namespace ImmersedMetric

section LogReading
variable {T : SchFT ℂ} {Δ : Set T.X} {x : T.ratPt}

/-- A linear functional on the logarithmic stalk induces a relative
algebraic tangent by evaluation on ordinary differentials. -/
def logTangent (Δ : Set T.X) (x : T.ratPt) :
    letI := x.val.evalOs.toAlgebra
    ((logCotangent T.π Δ) x.val.support →ₗ[T.X.Os x.val.support] ℂ) →ₗ[ℂ]
      T.π.Tangent x.val := by
  let := x.val.evalOs.toAlgebra
  let B := logCotangent.family T.π Δ
  let D := B.diff.stalk x.val.support
  refine { toFun := fun δ ↦ RingHom.Tangent.mk (fun a ↦ δ (logCotangent.dx T.π Δ x.val.support a))
             (fun a b ↦ by rw [map_add, map_add]) ?_ ?_
           map_add' := fun _ _ ↦ RingHom.Tangent.ext fun _ ↦ rfl
           map_smul' := fun _ _ ↦ RingHom.Tangent.ext fun _ ↦ rfl }
  · intro a b
    change δ (D.dx (a * b)) = _
    have hd : D.dx (a * b) = a • logCotangent.dx T.π Δ x.val.support b +
        b • logCotangent.dx T.π Δ x.val.support a := D.dx_mul _ _
    rw [hd, map_add, map_smul, map_smul]
    rfl
  · intro a
    have h : logCotangent.dx T.π Δ x.val.support (T.π.mapOs x.val.support a) = 0 :=
      Diff.rel_dx (B.π.log.stalk x.val.support) a
    rw [h, map_zero]

/-- Away from the boundary the ordinary differentials detect every
logarithmic cotangent functional, with no choice of a basis. -/
theorem logTangent_injective (hx : x.val.support ∉ Δ) :
    Function.Injective (logTangent Δ x) := by
  let := x.val.evalOs.toAlgebra
  intro δ ε he
  let D := (logCotangent.family T.π Δ).diff.stalk x.val.support
  have hd (a : T.X.Os x.val.support) : δ (D.dx a) = ε (D.dx a) := DFunLike.congr_fun he a
  apply Diff.omega_ext (D := D) hd
  intro m
  have hu : IsUnit (logCotangent.α Δ x.val.support m) :=
    LogSch.trivialAt_divisorial T.X (U := Δᶜ) hx m
  apply hu.smul_left_cancel.mp
  rw [← map_smul, ← map_smul]
  exact (congrArg δ (D.dx_α m)).symm.trans ((hd _).trans (congrArg ε (D.dx_α m)))

/-- An interior tangent extends to a functional on logarithmic forms.
Smooth local coordinates give a basis; no SNC assumption at infinity. -/
theorem logTangent_surjective [Smooth T.π] (hx : x.val.support ∉ Δ) :
    Function.Surjective (logTangent Δ x) := by
  let := x.val.evalOs.toAlgebra
  intro v
  let B := logCotangent.family T.π Δ
  have hu : (B.π.log.stalk x.val.support).IsStrict :=
    Prelog.Hom.IsStrict.of_trivial _
      (fun m ↦ (LogSch.trivialAt_units _ _ m).map _)
      (LogSch.trivialAt_divisorial T.X (U := Δᶜ) hx)
  obtain ⟨a,h⟩ := (T.π.smoothAt x.val.support).exists_chart
  let β : Module.Basis _ (T.X.Os x.val.support) (logCotangent T.π Δ x.val.support) :=
    B.strictBasis hu h
  refine ⟨β.constr ℂ (T.π.tangentEval x.val a v), ?_⟩
  apply (h.bijective_tangentEval (x := x.val)).1
  funext i
  have hβ : β i = logCotangent.dx T.π Δ x.val.support (a i) := B.strictBasis_apply hu h i
  exact (congrArg (β.constr ℂ (T.π.tangentEval x.val a v)) hβ.symm).trans
    (β.constr_basis ℂ (T.π.tangentEval x.val a v) i)

variable {O : SchFT ℂ} (j : O ⟶ T) [IsOpenImmersion j.hom] [Smooth T.π]

/-- Canonical identification of analytic tangents on the open and log
cotangent functionals on the model. It depends on no analytic coordinates. -/
def logEval {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ) :
    letI := (j.pt y).val.evalOs.toAlgebra
    Tg y ≃ₗ[ℂ] ((logCotangent T.π Δ) (j.pt y).val.support →ₗ[T.X.Os (j.pt y).val.support] ℂ) :=
  (LinearEquiv.ofBijective (dHol j.pt y) (j.hom.holIsoAt_an j.over y).bijective_dHol).trans
    ((LinearEquiv.ofBijective _ (T.π.bijective_tgToTangent (j.pt y))).trans
      (LinearEquiv.ofBijective (logTangent Δ (j.pt y))
        ⟨logTangent_injective hy, logTangent_surjective hy⟩).symm)

/-- Evaluation of an exact differential is the actual analytic derivative. -/
theorem logEval_dx {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ) (u : Tg y)
    (a : T.X.Os (j.pt y).val.support) :
    logEval j hy u (logCotangent.dx T.π Δ (j.pt y).val.support a) =
      T.π.tgToTangent (j.pt y) (dHol j.pt y u) a := by
  let e := LinearEquiv.ofBijective (logTangent Δ (j.pt y))
    ⟨logTangent_injective hy, logTangent_surjective hy⟩
  exact DFunLike.congr_fun (e.apply_symm_apply (T.π.tgToTangent (j.pt y) (dHol j.pt y u))) a

/-- Read actual cotangent stalk elements in the dual of the intrinsic
analytic tangent; no inverse to a comparison map is postulated. -/
def logRead {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ) :
    letI := (j.pt y).val.evalOs.toAlgebra
    (logCotangent T.π Δ) (j.pt y).val.support →ₗ[T.X.Os (j.pt y).val.support]
      Module.Dual ℂ (Tg y) := by
  let := (j.pt y).val.evalOs.toAlgebra
  exact {
    toFun := fun a ↦ {
      toFun := fun u ↦ logEval j hy u a
      map_add' := fun u v ↦ by rw [map_add]; rfl
      map_smul' := fun r v ↦ by rw [map_smul]; rfl }
    map_add' := fun a b ↦ LinearMap.ext fun u ↦ map_add (logEval j hy u) a b
    map_smul' := fun r a ↦ LinearMap.ext fun u ↦ map_smul (logEval j hy u) r a }

def logFiberRead {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ) :
    Fiber (logCotangent T.π Δ) (j.pt y).val →ₗ[ℂ] Module.Dual ℂ (Tg y) := by
  let := (j.pt y).val.evalOs.toAlgebra
  exact (logRead j hy).liftBaseChange ℂ

theorem logFiberRead_tmul {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ)
    (a : (logCotangent T.π Δ) (j.pt y).val.support) (u : Tg y) :
    letI := (j.pt y).val.evalOs.toAlgebra
    logFiberRead j hy (1 ⊗ₜ[T.X.Os (j.pt y).val.support] a) u = logEval j hy u a := by
  let := (j.pt y).val.evalOs.toAlgebra
  unfold logFiberRead
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

end LogReading
end ImmersedMetric

namespace ImmersedMetric
section Interior
variable {O T : SchFT ℂ} (j : O ⟶ T) [IsOpenImmersion j.hom] [Smooth T.π]
  {Δ : Set T.X} {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ)
  {q : O.ratPt → Flag M}

/-- The same metric on *algebraic* logarithmic tangent vectors at an
interior point, transported by the canonical comparison. -/
def onLog (q : O.ratPt → Flag M) :=
  form M ((differential q y).comp (logEval j hy).symm.toLinearMap)

theorem onLog_eval (u v : Tg y) :
    onLog j hy q (logEval j hy u) (logEval j hy v) = intrinsic q y u v := by
  unfold onLog
  rw [form_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem onLog_regular_iff : Regular (onLog j hy q) ↔ Regular (intrinsic q y) := by
  unfold onLog
  rw [regular_iff (q y) (fun u ↦ graded_degree _ (dHol q y ((logEval j hy).symm u))),
    intrinsic_regular_iff]
  exact Function.Injective.of_comp_iff' (differential q y) (logEval j hy).symm.bijective

variable {N : ModSh.{0,0,0} T.X.𝒪} (ψ : N.Hom (logCotangent T.π Δ))

/-- Dual Nakayama in the actual analytic tangent. In the interior even
finite generation of the target stalk follows from smoothness. -/
theorem surjective_of_null_test
    (h : ∀ v : Tg y, (∀ a, logEval j hy v (ψ (j.pt y).val.support a) = 0) → v = 0) :
    Function.Surjective (ψ (j.pt y).val.support) := by
  let x := (j.pt y).val
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (T.X.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  let B := logCotangent.family T.π Δ
  have hu : (B.π.log.stalk x.support).IsStrict :=
    Prelog.Hom.IsStrict.of_trivial _
      (fun m ↦ (LogSch.trivialAt_units _ _ m).map _)
      (LogSch.trivialAt_divisorial T.X (U := Δᶜ) hy)
  obtain ⟨a,ha⟩ := (T.π.smoothAt x.support).exists_chart
  let β : Module.Basis _ (T.X.Os x.support) (logCotangent T.π Δ x.support) :=
    B.strictBasis hu ha
  let := Module.Finite.of_basis β
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.span_eq (LinearMap.range (ψ x.support))]
  apply IsLocalRing.span_eq_top_of_dual_field (A := T.X.Os x.support) (K := ℂ) (v := ψ x.support)
  intro δ hd
  obtain ⟨u,rfl⟩ := (logEval j hy).surjective δ
  rw [h u hd, map_zero]

/-- A single coefficient identity at one regular point replaces `Compared`.
The algebraic sections and endomorphisms need not be bases or independent.
There is no chart, choice of readout, dense comparison set, or rank bound. -/
theorem surjective_of_one_column (hr : Regular (intrinsic q y))
    {ι : Type} [Fintype ι] (a : ι → N (j.pt y).val.support) (w : ι → Module.End ℂ V)
    (hc : ∀ v : Tg y, differential q y v =
      ∑ i, logEval j hy v (ψ (j.pt y).val.support (a i)) • w i) :
    Function.Surjective (ψ (j.pt y).val.support) := by
  apply surjective_of_null_test j hy ψ
  intro v hv
  apply (intrinsic_regular_iff _ _).mp hr
  rw [map_zero, hc]
  simp only [hv, zero_smul, Finset.sum_const_zero]

end Interior

section Tensor
variable {X : Scheme.{0}} {A B E N : ModSh.{0,0,0} X.𝒪}

/-- Evaluate a single algebraic Higgs tensor in a residue-field direction.
The value is a vector of the actual next graded fibre. -/
def residueValue (x : X.pt ℂ) :
    letI := x.evalOs.toAlgebra
    (A x.support →ₗ[X.Os x.support] ℂ) →
      ((B x.support ⊗[X.Os x.support] A x.support) →ₗ[X.Os x.support] Fiber B x) := by
  let := x.evalOs.toAlgebra
  intro δ
  exact (δ.rTensor (B x.support)).comp
    (TensorProduct.comm (X.Os x.support) (B x.support) (A x.support)).toLinearMap

theorem residueValue_tmul (x : X.pt ℂ) :
    letI := x.evalOs.toAlgebra
    ∀ (δ : A x.support →ₗ[X.Os x.support] ℂ) (b : B x.support) (a : A x.support),
      residueValue (B := B) (A := A) x δ (b ⊗ₜ[X.Os x.support] a) =
        δ a ⊗ₜ[X.Os x.support] b := by
  let := x.evalOs.toAlgebra
  intro δ b a
  rfl

/-- Matrix entry of a graded vector in the complex fibre. -/
def entry (ev : N.Pairing B X.𝒪.self) (x : X.pt ℂ) (g : N x.support) :
    Fiber B x →ₗ[ℂ] ℂ := by
  let := x.evalOs.toAlgebra
  let l : B x.support →ₗ[X.Os x.support] X.Os x.support := ev x.support g
  exact ((Algebra.linearMap (X.Os x.support) ℂ).comp l).liftBaseChange ℂ

/-- The contraction formula over the residue field, for an arbitrary tensor
rather than just a simple tensor or an assumed decomposition. -/
theorem entry_residueValue (θ : E.Hom (B.tensor A)) (ev : N.Pairing B X.𝒪.self)
    (x : X.pt ℂ) : letI := x.evalOs.toAlgebra
    ∀ (δ : A x.support →ₗ[X.Os x.support] ℂ) (g : N x.support) (e : E x.support),
      entry ev x g (residueValue (A := A) (B := B) x δ (θ x.support e)) =
        δ (ks θ ev x.support (g ⊗ₜ[X.𝒪 x.support] e)) := by
  let := x.evalOs.toAlgebra
  intro δ g e
  unfold ks
  simp only [ModSh.Hom.comp_stalk, LinearMap.comp_apply]
  rw [ModSh.Hom.tensor_tmul]
  generalize θ x.support e = t
  change B x.support ⊗[X.𝒪 x.support] A x.support at t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul b a =>
    change entry ev x g (δ a ⊗ₜ[X.Os x.support] b) = δ (ev x.support g b • a)
    unfold entry
    rw [LinearMap.liftBaseChange_tmul]
    have he : δ (ev x.support g b • a) = x.evalOs (ev x.support g b) * δ a :=
      map_smul δ (show X.Os x.support from ev x.support g b) a
    rw [he]
    exact mul_comm _ _

/-- If the algebraic pairing supplies the full stalk dual, its entries
separate the complex fibre. No choice of a dual frame is needed as input. -/
theorem entry_separates (ev : N.Pairing B X.𝒪.self) (x : X.pt ℂ)
    {r : ℕ} (hB : B.VBOfRank r) (hdual : Function.Surjective (ev x.support))
    (w : Fiber B x) (hw : ∀ g, entry ev x g w = 0) : w = 0 := by
  let := x.evalOs.toAlgebra
  obtain ⟨b⟩ := hB.exists_os_basis x.support
  apply (b.baseChange ℂ).ext_elem
  intro i
  obtain ⟨g,hg⟩ := hdual (b.coord i)
  have he : entry ev x g = (b.baseChange ℂ).coord i := by
    apply (b.baseChange ℂ).ext
    intro k
    rw [Module.Basis.baseChange_apply]
    unfold entry
    rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact congrArg x.evalOs (DFunLike.congr_fun hg (b k))
  rw [map_zero, Finsupp.zero_apply]
  exact (DFunLike.congr_fun he.symm w).trans (hw g)

end Tensor

section Algebraization
variable {O T : SchFT ℂ} (j : O ⟶ T) [IsOpenImmersion j.hom] [Smooth T.π]
  {Δ : Set T.X} {y : O.ratPt} (hy : (j.pt y).val.support ∉ Δ)
  {q : O.ratPt → Flag M} {B E N : ModSh.{0,0,0} T.X.𝒪}

/-- A single algebraic grade and a single source vector suffice. The map
from its target fibre need not be injective, nor even an isomorphism. -/
theorem surjective_of_higgs_value (hr : Regular (intrinsic q y))
    (θ : E.Hom (B.tensor (logCotangent T.π Δ))) (ev : N.Pairing B T.X.𝒪.self)
    (hsep : ∀ t : Fiber B (j.pt y).val, (∀ g, entry ev (j.pt y).val g t = 0) → t = 0)
    (e : E (j.pt y).val.support) (ρ : Fiber B (j.pt y).val →ₗ[ℂ] Module.End ℂ V)
    (hc : ∀ v : Tg y, ρ (residueValue (B := B) (A := logCotangent T.π Δ)
      (j.pt y).val (logEval j hy v) (θ (j.pt y).val.support e)) = differential q y v) :
    Function.Surjective (ks θ ev (j.pt y).val.support) := by
  apply surjective_of_null_test j hy (ks θ ev)
  intro v hv
  apply (intrinsic_regular_iff _ _).mp hr
  rw [map_zero, ← hc]
  have ht : residueValue (B := B) (A := logCotangent T.π Δ) (j.pt y).val
      (logEval j hy v) (θ (j.pt y).val.support e) = 0 := by
    apply hsep
    intro g
    exact (entry_residueValue θ ev (j.pt y).val (logEval j hy v) g e).trans (hv _)
  rw [ht, map_zero]

variable [IsIntegral T.X]

theorem big_log_of_one_column (hΔ : SNCN T.π Δ n) (C : Grading (logCotangent T.π Δ) N)
    (hr : Regular (intrinsic q y)) {ι : Type} [Fintype ι]
    (a : ι → C.source (j.pt y).val.support) (w : ι → Module.End ℂ V)
    (hc : ∀ v : Tg y, differential q y v =
      ∑ i, logEval j hy v (C.contraction (j.pt y).val.support (a i)) • w i)
    (hk : KernelBound C.contraction.ker.mod (C.rank - n)) (hw : Big C.weight) :
    Big (logCanonical T.π Δ) := by
  have hs := surjective_of_one_column j hy C.contraction hr a w hc
  have ha := C.determinant (H := C.weight) (l := 1) hΔ
    (C.separates_of_stalk hΔ.logCot hs) hk
    (by simpa using (approximable_of_qEff (X := T.X) qEff_one))
  simpa only [pow_one, mul_div_cancel] using ha.big_mul_pow hw 1

end Algebraization
end ImmersedMetric

namespace ImmersedPatch
variable (I : ImmersedPatch J₀) {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  (F : SelectedFrame G H L I.f I.patch)

/-- Local metric data for an actual representative, not just a chart on
an abstract period domain. The choice of the sheet is recorded. -/
structure MetricSheet (y : I.patch.O.ratPt) where
  i : I.J.obj.ratPt
  c : Chart I.patch.T.ratPt I.patch.O.ratPt
  mem : y ∈ c.target
  projection : ⇑c = I.patch.g.pt
  sub : c.source ⊆ I.patch.v.pt ⁻¹' F.A i
  good : let q := F.q i ∘ I.patch.v.pt ∘ c.symm
         ∀ z ∈ c.target, HolAt q z ∧ Quotient.mk _ (q z) = F.period z ∧ Regular (intrinsic q z)
  horizontal : ChartHorizontal c.target (F.q i ∘ I.patch.v.pt ∘ c.symm)
  ambient : ∀ x ∈ c.source, intrinsic (F.q i ∘ I.patch.v.pt ∘ c.symm) (I.patch.g.pt x) =
    I.ambientMetric (L (I.f.pt i)) x

theorem exists_metricSheet {y : I.patch.O.ratPt} (hy : y ∈ I.polarizedLocus F) :
    Nonempty (I.MetricSheet F y) := by
  obtain ⟨i,c,hc,he,hs,hq,hh,hd⟩ := I.metric_sheet F hy
  exact ⟨⟨i,c,hc,he,hs,hq,hh,hd⟩⟩

namespace MetricSheet
variable {I F} {y : I.patch.O.ratPt} (s : I.MetricSheet F y)

def rep := F.q s.i ∘ I.patch.v.pt ∘ s.c.symm

theorem regular : Regular (intrinsic s.rep y) := (s.good y s.mem).2.2

variable {T : SchFT ℂ} (j : I.patch.O ⟶ T) [IsOpenImmersion j.hom] [Smooth T.π]
  {Δ : Set T.X}

theorem log_regular {z : I.patch.O.ratPt} (hz : z ∈ s.c.target)
    (h : (j.pt z).val.support ∉ Δ) : Regular (onLog j h s.rep) :=
  (onLog_regular_iff j h).mpr (s.good z hz).2.2

end MetricSheet
end ImmersedPatch

namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable (P : PolarizedCover J₀) (I : ImmersedPatch J₀)

/-- The cover and immersion alone give a nonempty open dense locus with
metric sheets. Every smooth model carries the log metric there, wherever
the point lies off the boundary. -/
theorem exists_immersed_metric :
    letI := finiteDimensional_real P.b
    ∃ F : SelectedFrame P.Γ P.W (J₀.liftReduced P.selected) I.f I.patch,
      IsOpen (I.polarizedLocus F) ∧ Dense (I.polarizedLocus F) ∧
      (I.polarizedLocus F).Nonempty ∧ ∀ y ∈ I.polarizedLocus F, Nonempty (I.MetricSheet F y) := by
  let := finiteDimensional_real P.b
  obtain ⟨F,ho,hd⟩ := P.exists_immersed_frames I
  obtain ⟨p⟩ := ratPt_of_dim_pos I.patch.O I.patch.pos
  exact ⟨F,ho,hd,(mem_closure_iff_frequently.mp (hd p)).exists,fun _ ↦ I.exists_metricSheet F⟩

end PolarizedCover

namespace ImmersedMetric
variable {X : Scheme.{0}} [IsIntegral X] {A E B : ModSh.{0,0,0} X.𝒪}

/-- The compared degree-zero arrow can occur anywhere in the grading. -/
inductive Occurs (a : Higgs.Arrow A E B) : {N : ModSh.{0,0,0} X.𝒪} → Grading A N → Prop
  | last : Occurs a (.last a)
  | head (tail : Grading A B) : Occurs a (.cons a tail)
  | next {N D : ModSh.{0,0,0} X.𝒪} (b : Higgs.Arrow A N D) {tail : Grading A D}
      (h : Occurs a tail) : Occurs a (.cons b tail)

theorem Occurs.surjective {a : Higgs.Arrow A E B} {N : ModSh.{0,0,0} X.𝒪}
    {C : Grading A N} (h : Occurs a C) {x : X} (hs : Function.Surjective (ks a.θ a.ev x)) :
    Function.Surjective (C.contraction x) := by
  induction h with
  | last => exact hs
  | head tail =>
    intro u
    obtain ⟨v,hv⟩ := hs u
    refine ⟨(v,0),?_⟩
    change ks a.θ a.ev x v + tail.contraction x 0 = u
    rw [map_zero, add_zero, hv]
  | @next N D b tail h ih =>
    intro u
    obtain ⟨v,hv⟩ := ih u
    refine ⟨(0,v),?_⟩
    change ks b.θ b.ev x 0 + tail.contraction x v = u
    rw [map_zero, zero_add, hv]

end ImmersedMetric

namespace ImmersedPatch.MetricSheet
open scoped ComplexOrder
variable {I : ImmersedPatch J₀} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  {F : SelectedFrame G H L I.f I.patch} {y : I.patch.O.ratPt} (s : I.MetricSheet F y)
  {T : SchFT ℂ} (j : I.patch.O ⟶ T) [IsOpenImmersion j.hom] [Smooth T.π]
  {Δ : Set T.X} {B E N : ModSh.{0,0,0} T.X.𝒪}

/-- Positive Gram determinant in every frame of the actual logarithmic
 tangent fibre, throughout the interior of the sheet. -/
theorem log_volume {z : I.patch.O.ratPt} (hz : z ∈ s.c.target)
    (h : (j.pt z).val.support ∉ Δ) {ι : Type} [Fintype ι] [DecidableEq ι] :
    letI := (j.pt z).val.evalOs.toAlgebra
    ∀ β : Module.Basis ι ℂ ((logCotangent T.π Δ) (j.pt z).val.support →ₗ[T.X.Os
      (j.pt z).val.support] ℂ),
      (gram (onLog j h s.rep) β).PosDef ∧ 0 < (gram (onLog j h s.rep) β).det.re ∧
      (gram (onLog j h s.rep) β).det ≠ 0 :=
  (s.log_regular j hz h).volume

variable [IsIntegral T.X]

/-- No dense comparison or input rank bound. One arrow at one point gives
surjectivity of the entire grading, with its original kernel and weight. -/
theorem big_log_of_higgs_value (h : (j.pt y).val.support ∉ Δ) (hΔ : SNCN T.π Δ n)
    {C : Grading (logCotangent T.π Δ) N} {a : Higgs.Arrow (logCotangent T.π Δ) E B}
    (ha : Occurs a C) {r : ℕ} (hB : B.VBOfRank r)
    (hdual : Function.Surjective (a.ev (j.pt y).val.support))
    (e : E (j.pt y).val.support) (ρ : Fiber B (j.pt y).val →ₗ[ℂ] Module.End ℂ V)
    (hc : ∀ v : Tg y, ρ (residueValue (B := B) (A := logCotangent T.π Δ)
      (j.pt y).val (logEval j h v) (a.θ (j.pt y).val.support e)) = differential s.rep y v)
    (hk : KernelBound C.contraction.ker.mod (C.rank - n)) (hw : Big C.weight) :
    Big (logCanonical T.π Δ) := by
  have hsep := entry_separates a.ev (j.pt y).val hB hdual
  have hs := ha.surjective (surjective_of_higgs_value j h s.regular a.θ a.ev hsep e ρ hc)
  have hd := C.determinant (H := C.weight) (l := 1) hΔ
    (C.separates_of_stalk hΔ.logCot hs) hk
    (by simpa using (approximable_of_qEff (X := T.X) qEff_one))
  simpa only [pow_one, mul_div_cancel] using hd.big_mul_pow hw 1

end ImmersedPatch.MetricSheet
end Positive.Active

#print axioms Positive.Active.ImmersedMetric.regular_iff
#print axioms Positive.Active.ImmersedMetric.intrinsic_regular_iff
#print axioms Positive.Active.ImmersedMetric.metric_eq_form
#print axioms Positive.Active.ImmersedPatch.ambientMetric_open_dense
#print axioms Positive.Active.ImmersedPatch.metric_sheet
#print axioms Positive.Active.ImmersedPatch.regular_coordinates
#print axioms Positive.Active.ImmersedMetric.exists_regular_jet
#print axioms Positive.Active.ImmersedMetric.logEval_dx
#print axioms Positive.Active.ImmersedMetric.logFiberRead_tmul
#print axioms Positive.Active.ImmersedMetric.onLog_regular_iff
#print axioms Positive.Active.ImmersedMetric.surjective_of_one_column
#print axioms Positive.Active.ImmersedMetric.entry_residueValue
#print axioms Positive.Active.ImmersedMetric.entry_separates
#print axioms Positive.Active.ImmersedMetric.surjective_of_higgs_value
#print axioms Positive.Active.ImmersedMetric.big_log_of_one_column
#print axioms Positive.Active.PolarizedCover.exists_immersed_metric
#print axioms Positive.Active.ImmersedPatch.MetricSheet.log_volume
#print axioms Positive.Active.ImmersedPatch.MetricSheet.big_log_of_higgs_value
