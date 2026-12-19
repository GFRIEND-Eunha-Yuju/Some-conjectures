import DengGaugeProjection
import DengGradedFrame

/-! # Regular subquotient frames on a common crossing box

A section of the prolonged filtration is read in the ambient zero-weight
lattice.  On the complement of the divisor this recovers exactly the
single-valued quotient columns, before taking any Hodge projection.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
theorem point_box {t : Cn (I.n + I.C.dim)} (ht : t ∈ I.box) :
    I.point t ∈ I.C.patch ∧ (I.point t).val.support ∉ (Set.range D.w.hom)ᶜ ∧
      I.t (I.point t) = t ∧ HolAt I.point t := by
  have hc := crossing_coord D I.ι I.C
  have hu : t ∈ interiorBox (I.n+I.C.dim) I.C.radius := fun i => (ht i).1
  obtain ⟨hp,he⟩ := crossing_right D I.ι I.C hu
  refine ⟨hp, ?_, he, hc.2.2.1 hu⟩
  have e : D.w.pt (crossingOpen D I.ι I.C t) = I.point t := hc.2.2.2.2.2 t ht
  rw [← e]
  exact fun hn => hn ⟨(crossingOpen D I.ι I.C t).val.support, rfl⟩

omit [IsOpenImmersion j.hom] in
theorem small_box {W : Set D.Z.ratPt} (hw : W ∈ 𝓝 x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < I.C.radius ∧
      Set.MapsTo I.point (interiorBox (I.n + I.C.dim) δ) W := by
  have hz : I.t x = 0 := (crossing_coord D I.ι I.C).1
  have he : I.point 0 = x := by rw [← hz]; exact crossing_inv D I.ι I.C I.C.mem_patch
  have hh : HolAt I.point 0 := (crossing_coord D I.ι I.C).2.2.1
    (fun i => by simp [I.C.pos])
  have hh' : W ∈ 𝓝 (I.point 0) := he.symm ▸ hw
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hh.continuousAt.preimage_mem_nhds hh')
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min hε I.C.pos)
  refine ⟨δ,hδ,(lt_min_iff.mp hd).2,fun t ht => h ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact ((pi_norm_lt_iff hδ).mpr ht).trans (lt_min_iff.mp hd).1

end GeneralChart

section
variable {Z : SchFT ℂ} {E : Set Z.X} {k' a' l : ℕ}
    {B : System E k'} {i y : Z.ratPt} {P₁ P₂ : Z.ratPt → Submodule ℂ (Cn k')}
    {u : B.prolong P₁ ≤ B.prolong P₂} {A : GradedFrame.Frame (ModSh.Sub.inclusion u) a' l}

/-- Change the two subspaces, not the quotient type by a dependent rewrite. -/
theorem reads_in_subspaces (hr : Reads B i (P := P₁) (Q := P₂) u A y)
    {T₁ T₂ : Submodule ℂ (Cn k')} (h₁ : stepImage B i P₁ y = T₁) (h₂ : stepImage B i P₂ y = T₂) :
    let v := fun j => stepEval B i P₂ y (A.v j y)
    (∀ j, v j ∈ T₂) ∧ LinearIndependent ℂ (fun j => T₁.mkQ (v j)) ∧
      Submodule.span ℂ (Set.range (fun j => T₁.mkQ (v j))) = T₂.map T₁.mkQ := by
  subst T₁ T₂
  exact ⟨fun j => Submodule.subset_span ⟨A.v j y,rfl⟩,hr⟩
end

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
set_option maxHeartbeats 4500000

set_option maxRecDepth 4096 in
theorem general_stepImage_near (p : ℤ) (x : D.Z.ratPt) (hp : (I₀ x).RankBound p) :
    ∀ᶠ y in 𝓝 x, y.val.support ∉ Δ → stepImage (𝒜) x (r.generalFibreStep h D p) y =
      (I₀ x).m.gauged p ((I₀ x).t y) := by
  refine (r.generalFlag_normal h D p x hp).elim fun L hL => hL.elim fun v hv => ?_
  have he := eventually_stepImage_eq_comap_of_normal (𝒜) x (P := r.generalFibreStep h D p)
    (L := L) (v := v) ((𝒜).center x) hv.1 hv.2.2.2
  filter_upwards [he,(I₀ x).C.open_patch.mem_nhds (I₀ x).C.mem_patch] with y hy hw hz
  refine (hy hz).trans ?_
  apply Submodule.ext
  intro w
  exact r.generalFibreStep_iff h D x (z := y) hw hz p w

/-- The data referring to a sheaf frame at a centre. Importantly, there is
no assumption here on the punctured graded Hodge bundle. -/
structure ChartLift (x : D.Z.ratPt) (p : ℤ) (b₁ l : ℕ) where
  A : GradedFrame.Frame (ModSh.Sub.inclusion (r.generalFlag_succ h D p)) b₁ l
  mem : x ∈ A.U
  reads : ∀ y ∈ A.U, Reads (𝒜) x (P := r.generalFibreStep h D (p+1))
    (Q := r.generalFibreStep h D p) (r.generalFlag_succ h D p) A y

def chartLift (x : D.Z.ratPt) (p : ℤ) (hu : (I₀ x).RankBound (p+1)) (hl : (I₀ x).RankBound p) :
    r.ChartLift h D x p ((I₀ x).m.rankAtCenter (p+1))
      ((I₀ x).m.rankAtCenter p - (I₀ x).m.rankAtCenter (p+1)) :=
  let e := r.generalGrade_frame h D p x hu hl
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2⟩

namespace ChartLift
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l : ℕ} (C : r.ChartLift h D x p b₁ l)

abbrev vec (j : Fin l) (y : D.Z.ratPt) : Cn k₀ :=
  stepEval (𝒜) x (r.generalFibreStep h D p) y (C.A.v j y)

theorem vec_hol (j : Fin l) {y : D.Z.ratPt} (hy : y ∈ C.A.U) (hw : y ∈ (I₀ x).C.patch) :
    HolAt (C.vec j) y :=
  stepEval_holAt (𝒜) x (P := r.generalFibreStep h D p) (s := C.A.v j) hw (C.A.rv j hy)

def Fits (δ : ℝ) : Prop := ∀ t ∈ sncBox (normalAxes (I₀ x).n (I₀ x).C.dim) δ,
    (I₀ x).point t ∈ C.A.U ∧
    stepImage (𝒜) x (r.generalFibreStep h D (p+1)) ((I₀ x).point t) = (I₀ x).m.gauged (p+1) t ∧
    stepImage (𝒜) x (r.generalFibreStep h D p) ((I₀ x).point t) = (I₀ x).m.gauged p t

theorem fits_near (hu : (I₀ x).RankBound (p+1)) (hl : (I₀ x).RankBound p) :
    ∃ ε, 0 < ε ∧ ε < (I₀ x).C.radius ∧ ∀ δ ≤ ε, C.Fits δ := by
  have hW := (C.A.op.eventually_mem C.mem).and
    ((r.general_stepImage_near h D (p+1) x hu).and (r.general_stepImage_near h D p x hl))
  obtain ⟨ε,hε,he,hw⟩ := (I₀ x).small_box hW
  refine ⟨ε,hε,he,fun δ hδ t ht => ?_⟩
  have ht' : t ∈ (I₀ x).box := fun i => ⟨((ht i).1.trans_le hδ).trans he,(ht i).2⟩
  obtain ⟨_,hz,eq,_⟩ := (I₀ x).point_box ht'
  obtain ⟨hm,hu',hl'⟩ := hw (show t ∈ interiorBox _ ε from fun i => (ht i).1.trans_le hδ)
  exact ⟨hm,(hu' hz).trans (congrArg ((I₀ x).m.gauged (p+1)) eq),
    (hl' hz).trans (congrArg ((I₀ x).m.gauged p) eq)⟩

/-- Read the actual analytic lifts, not arbitrary meromorphic representatives. -/
def quotient {δ : ℝ} (hle : δ ≤ (I₀ x).C.radius) (hw : C.Fits δ) :
    (I₀ x).m.QuotColumns δ p l where
  v j := C.vec j ∘ (I₀ x).point
  hol t ht j := by
    have ht' : t ∈ (I₀ x).box := fun i => ⟨(ht i).1.trans_le hle,(ht i).2⟩
    obtain ⟨hp,_,_,ha⟩ := (I₀ x).point_box ht'
    exact ((C.vec_hol j (hw t ht).1 hp).comp ha).analyticAt
  mem t ht := (reads_in_subspaces (C.reads _ (hw t ht).1) (hw t ht).2.1 (hw t ht).2.2).1
  ind t ht := (reads_in_subspaces (C.reads _ (hw t ht).1) (hw t ht).2.1 (hw t ht).2.2).2.1
  span t ht := (reads_in_subspaces (C.reads _ (hw t ht).1) (hw t ht).2.1 (hw t ht).2.2).2.2

/-- Two adjacent steps can be evaluated and differentiated on the same
punctured polydisc, even if their original sheaf frames differ. -/
theorem common_box {p' : ℤ} {b₂ l₂ : ℕ} (C' : r.ChartLift h D x p' b₂ l₂)
    (hu : (I₀ x).RankBound (p+1)) (hl : (I₀ x).RankBound p)
    (hu' : (I₀ x).RankBound (p'+1)) (hl' : (I₀ x).RankBound p') :
    ∃ δ, 0 < δ ∧ δ < (I₀ x).C.radius ∧ C.Fits δ ∧ C'.Fits δ := by
  obtain ⟨ε,hε,he,hw⟩ := C.fits_near hu hl
  obtain ⟨ε',hε',_,hw'⟩ := C'.fits_near hu' hl'
  exact ⟨min ε ε',lt_min hε hε',(min_le_left _ _).trans_lt he,
    hw _ (min_le_left _ _),hw' _ (min_le_right _ _)⟩
end ChartLift

#print axioms GeneralChart.point_box
#print axioms GeneralChart.small_box
#print axioms reads_in_subspaces
#print axioms general_stepImage_near
#print axioms chartLift
#print axioms ChartLift.vec_hol
#print axioms ChartLift.fits_near
#print axioms ChartLift.quotient
#print axioms ChartLift.common_box
end SelectedFrame.Restriction
end Positive.Active
end
