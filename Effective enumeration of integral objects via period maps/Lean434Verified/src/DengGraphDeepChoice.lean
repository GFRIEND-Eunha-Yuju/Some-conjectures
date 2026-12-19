import DengGraphWeightApplications
import DengGraphContraction
import DengGraphIndices

/-! # Choosing the deep sheet of a marked Griffiths power

Fix a balanced big line `A` of degree `d` on the original window. For each positive `k`
with `d*k` even, reduce for `A^k`, at the tensor weight computed in degree `d*k`. The
compact line of the graded reading is literally the numerator of both big twists.
No chain, terminal comparison or choice of extension is part of the input.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "w₊" => GradeDet.weight (S₊)
local notation "u₊" => r.graphGradeRanks h

/-- The index used by the projection in `gradeReadings`, not the tensor order. -/
abbrev graphP₀ (n : ℕ) := GriffithsPower.index n (w₊) (u₊)

/-- Full tensor weight, computed before choosing a quotient or a sheet. -/
abbrev graphTensorWeight (n : ℕ) :=
  GriffithsPower.order n (w₊) (u₊) * Int.toNat (2 * width M)

/-- The same weight computed from the actual positive graph slots. -/
theorem graphTensorWeight_eq_slots (n : ℕ) :
    r.graphTensorWeight h n =
      Fintype.card (TensorBlocks.Slots (graphSizes n (S₊) (r.graphStepRanks h))) *
        Int.toNat (2 * width M) := by
  rw [r.graphSizes_slots_card_eq_global_order h n]

/-- The complementary index is nonnegative. No lower bound on the ranks is needed. -/
theorem graphP₀_le_weight (n : ℕ) : r.graphP₀ h n ≤ r.graphTensorWeight h n :=
  Nat.le.intro (ResolvedPluckerChart.section_indices r h n)

section Sheet
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => B.boundary.divisor
local notation "E₁" => B.μ.hom ⁻¹' W.edge
local notation "ι₁" => forgetOff (Y := B.Z) (E := E₁) B.boundary.subset
local notation "v₁" => r.resolvedWeight h W B

/-- Only the omitted components on the chosen sheet matter. A logarithmic gauge
on that same sheet is an alternative when they meet the selected components. -/
def GraphBoundary : Prop := IsClosed (E₁ \ Δ) ∨ r.griffithsLogGauge h B

/-- Work directly on the resolved sheet, even for tensor weight zero, where the
successor-indexed `SectionModel.gradeReading_of_balanced` is not available. Pull the
balanced frames to the full boundary; uniqueness there identifies the compact line
obtained at the selected boundary with the exact pullback. -/
theorem gradeFrames_on_sheet {n : ℕ} {D : W.T.X.Line} (ha : BalancedPower h W n D)
    (he : Even n) (hs : r.GraphBoundary h W B) :
    r.GradeWeightFrames h W B n (B.μ.hom.lineMap D) := by
  obtain ⟨_,hf⟩ := ha
  obtain ⟨g,hg⟩ := r.compare_powers h W B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B)
  have hp := hf.pull_balanced W.snc B.μ (B.base_frames _)
  have hj := B.selected_frames (hg n).1
  have eq (p : Off (E₁)) : ((v₁) ^ n) ((ι₁) p) =
      ‖vals (g ^ n).val (B.sheetInv p)‖ * (baseWeight h W ^ n) (restrictMap B.μ W.edge p) := by
    have e := (hg n).2 (B.sheetInv p)
    rw [B.sheetInv_base,show B.activeOpen (B.sheetInv p) = (ι₁) p from
      Subtype.ext (B.sheetInv_active p)] at e
    exact e
  have hv (p : Off Δ) := pow_pos (r.resolvedWeight_pos h W B p) n
  obtain ⟨N,hN⟩ : ∃ N, r.MarkedTop h W B n N := by
    rcases hs with hc | hl
    · exact MetricCocycle.prolong B.active_snc _ hv
        (hp.frames_of_closed_diff B.full_snc B.boundary.subset hc hj eq)
    · exact r.markedTop_of_gauge h W B hl n
  obtain ⟨u,hu⟩ := hN
  have hc := r.griffiths_regularWeight h B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B) n
  have hn := hu.enlarge B.boundary.subset B.full_snc B.active_snc hv hc
    (s := (baseWeight h W ^ n) ∘ restrictMap B.μ W.edge) hj eq
  have hi := Prolongs.unique B.full_snc
    (fun p ↦ pow_pos (baseWeight_pos h W (restrictMap B.μ W.edge p)) n) ⟨_,hn⟩ hp
  exact r.gradeReading_of_markedTop h W B (Prolongs.change_line ⟨u,hu⟩ hi) he

end Sheet

section Model
variable {r W} {D : W.T.X.Line} {l : ℕ} (T : r.Twisted W D l)

/-- Add just a projective embedding. The projections `r`, `W`, `D`, `T` are
definitional, so passing to this model never reselects the deep sheet. -/
def Twisted.graphSectionModel : F.SectionModel l := by
  refine ⟨r,W,D,T,Classical.choice ?_⟩
  obtain ⟨ι,hι,g,hg⟩ := T.B.proj.embedding
  let _ := Fintype.ofFinite ι
  exact ⟨⟨ι,_,(Fintype.equivFin ι).symm,g,hg⟩⟩

/-- No separation assumption on the curve case, for any starting quotient. -/
theorem Twisted.graphBoundary_curve (hd : topologicalKrullDim P.O.X = 1) :
    r.GraphBoundary h W T.B :=
  .inl (closed_of_curve_boundary T.B.full_snc
    (T.graphSectionModel.curve_geometry hd).1.le Set.sdiff_subset)

end Model

open private finite_curve_boundary from WholeCurveWindow

/-- No boundary stratum of the base curve has positive dimension. Thus the
balanced model itself is big; there is no passage to a different big model. -/
theorem graphBase_big_curve {d : ℕ} {A : W.T.X.Line} (ha : BalancedPower h W d A)
    (hd : 0 < d) (hc : topologicalKrullDim P.O.X = 1) : Big A := by
  have hf : W.edge.Finite := finite_curve_boundary W.j W.dense
    ((Resolved.etale_dim W.j).symm.trans hc)
  apply ha.big_of_boundary_strata h W hd
  intro K _ _ hi hinf
  exact (hinf (hf.subset hi)).elim

/-- Data available immediately after deep reduction. In particular neither the
choice of the quotient nor either bigness assertion depends on separation of
boundary components upstairs. The degree `n` is the degree of the marking of `D`. -/
structure GraphReduction (n : ℕ) (start : FiniteImage (F.C.loopGroup r.b))
    {D : W.T.X.Line} {l : ℕ} (T : r.Twisted W D l) : Prop where
  refines : T.q.map.ker ≤ start.map.ker
  pos : 0 < n
  even : Even n
  balanced : BalancedPower h W n D
  big : Big D
  length : r.graphP₀ h n ≤ l
  two_big : Big (T.B.twist D l) ∧ Big (T.B.twist D l / boundaryLine T.B.boundary.divisor)

/-- Same reduction, now with the actual graded marking on its numerator. -/
structure GraphDeepChoice (n : ℕ) (start : FiniteImage (F.C.loopGroup r.b))
    {D : W.T.X.Line} {l : ℕ} (T : r.Twisted W D l) : Prop
    extends r.GraphReduction h W n start T where
  frames : r.GradeWeightFrames h W T.B n (T.B.μ.hom.lineMap D)

section Reduction
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {start : FiniteImage (F.C.loopGroup r.b)}
    {T : r.Twisted W D l}

/-- It suffices to check the boundary condition on this one chosen model. -/
theorem GraphReduction.with_boundary (Q : r.GraphReduction h W n start T)
    (hs : r.GraphBoundary h W T.B) : r.GraphDeepChoice h W n start T :=
  ⟨Q,r.gradeFrames_on_sheet h W T.B Q.balanced Q.even hs⟩

theorem GraphReduction.on_curve (Q : r.GraphReduction h W n start T)
    (hc : topologicalKrullDim P.O.X = 1) : r.GraphDeepChoice h W n start T :=
  Q.with_boundary (T.graphBoundary_curve h hc)

/-- Nonzero ordered contractions in the actual chart cannot outlast the
selected twist. This uses the projected vector, not an abstract chain. -/
theorem GraphReduction.contraction_length (Q : r.GraphReduction h W n start T)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (I : r.ResolvedPluckerChart h T.B) (c : U → T.B.Z.ratPt) (t : U)
    {x : Off T.B.boundary.divisor} (hi : x.val ∈ I.domain) (e : c t = x.val)
    (s : (HolSheaf (Off T.B.boundary.divisor)).Raw) (v : List U)
    (hne : I.gradeContraction n c t hi s v ≠ 0) :
    v.length ≤ r.graphP₀ h n ∧ r.graphP₀ h n ≤ l :=
  ⟨le_of_not_gt (fun hv ↦ hne (I.gradeContraction_zero n c t hi e s v hv)),Q.length⟩

/-- Expose the common numerator as a power of the pullback of the original
line. The tensor exponent `d*k` is not the exponent of this line. -/
theorem GraphDeepChoice.pullback {k : ℕ} {A : W.T.X.Line} {T : r.Twisted W (A^k) l}
    (Q : r.GraphDeepChoice h W n start T) :
    let N := (T.B.μ.hom.lineMap A)^k
    let E := boundaryLine T.B.boundary.divisor
    r.GradeWeightFrames h W T.B n N ∧ Big N ∧ Big (N / E^l) ∧ Big (N / E^l / E) := by
  simpa only [SheetModel.twist,map_pow] using
    And.intro Q.frames (And.intro (T.B.big_pull_of_big Q.big) Q.two_big)

end Reduction

/-- The base power is fixed before calling `twisted`. All depths and starting
quotients below refer to that single power, including when the weight is zero. -/
private theorem reduce_graph_power {d : ℕ} {A : W.T.X.Line} (hd : 0 < d)
    (ha : BalancedPower h W d A) (hb : Big A) (k : ℕ) (hk : 0 < k) (he : Even (d*k))
    (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
      r.GraphReduction h W (d*k) start T := by
  have hp := hb.pow hk
  obtain ⟨T,hle⟩ := r.twisted W (A^k) hp (r.graphTensorWeight h (d*k)) start
  exact ⟨T,hle,Nat.mul_pos hd hk,he,ha.balanced_pow h W k,hp,
    r.graphP₀_le_weight h (d*k),T.two_big⟩

/-- One clearing degree and one balanced big line work on the curve, before
any choice of the multiple or of the starting quotient. -/
theorem graphDeep_curve (hg : RationalBaseEstimate h W) (hc : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → Even (d*k) → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
          r.GraphDeepChoice h W (d*k) start T := by
  obtain ⟨d,hd,hclear⟩ := hg.clearing_degree h W
  obtain ⟨U,hU,-⟩ := baseFamily h W (hg.estimate h W)
  have ha : BalancedPower h W d (U d) := by simpa only [mul_one] using hclear 1 _ (hU _)
  have hb := graphBase_big_curve h W ha hd hc
  refine ⟨d,U d,hd,ha,hb,fun k hk he start ↦ ?_⟩
  obtain ⟨T,Q⟩ := r.reduce_graph_power h W hd ha hb k hk he start
  exact ⟨T,Q.on_curve hc⟩

/-- An explicit nonempty subfamily even if the clearing degree is odd. The
base line is still the original `A`, now raised to the power `2*k`. -/
theorem graphDeep_curve_twice (hg : RationalBaseEstimate h W)
    (hc : topologicalKrullDim P.O.X = 1) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^(2*k)) (r.graphTensorWeight h (2*(d*k))),
          r.GraphDeepChoice h W (2*(d*k)) start T := by
  obtain ⟨d,A,hd,ha,hb,H⟩ := r.graphDeep_curve h W hg hc
  refine ⟨d,A,hd,ha,hb,fun k hk start ↦ ?_⟩
  rw [mul_left_comm 2 d k]
  exact H (2*k) (by positivity) (even_iff_exists_two_mul.mpr ⟨d*k,mul_left_comm d 2 k⟩) start

variable {e : ℕ} {a : Cn e ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

/-- Normal unipotent boxes on the base curve give degree one. There is no
clearing factor in the weight or the twist, only the even power for the flat line. -/
theorem graphDeep_unipotent_curve (hu : r.UnipotentBaseBoxes h a W)
    (hc : topologicalKrullDim P.O.X = 1) :
    ∃ A : W.T.X.Line, BalancedPower h W 1 A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^(2*k)) (r.graphTensorWeight h (2*k)),
          r.GraphDeepChoice h W (2*k) start T := by
  obtain ⟨U,hU,-⟩ := baseFamily h W
    ((r.rationalBaseEstimate_of_unipotentAxes h a W hu).estimate h W)
  have ha := r.balanced_of_unipotentAxes h a W hu (hU 1)
  have hb := graphBase_big_curve h W ha one_pos hc
  refine ⟨U 1,ha,hb,fun k hk start ↦ ?_⟩
  have he : Even (1*(2*k)) := even_iff_exists_two_mul.mpr ⟨k,one_mul _⟩
  have ht := r.reduce_graph_power h W one_pos ha hb (2*k) (by positivity) he start
  rw [one_mul] at ht
  obtain ⟨T,Q⟩ := ht
  exact ⟨T,Q.on_curve hc⟩

open Deng.SmoothMetric Deng.SatSingular
variable {d : ℕ} {A : W.T.X.Line} {η : Form W.T.ratPt}

/-- In arbitrary dimension `SmoothMarked` in the *one* given positive degree
provides the balanced big model. The quotient is chosen before asking for
separation (or a log gauge), and only on the sheet actually obtained. -/
theorem graphDeep_smooth (hs : SmoothMarked h W d A η) (hd : 0 < d) :
    BalancedPower h W d A ∧ Big A ∧
      ∀ k : ℕ, 0 < k → Even (d*k) → ∀ start : FiniteImage (F.C.loopGroup r.b),
        ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
          r.GraphReduction h W (d*k) start T ∧
          (r.GraphBoundary h W T.B → r.GraphDeepChoice h W (d*k) start T) := by
  have ha := hs.balanced h W
  have hb := hs.big h W hd
  refine ⟨ha,hb,fun k hk he start ↦ ?_⟩
  obtain ⟨T,Q⟩ := r.reduce_graph_power h W hd ha hb k hk he start
  exact ⟨T,Q,Q.with_boundary⟩

/-- Direct entry when a separation argument applies to every refinement of
the starting quotient at this degree. No other degree or window is tested. -/
theorem graphDeep_smooth_of_separation (hs : SmoothMarked h W d A η) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) (he : Even (d*k)) (start : FiniteImage (F.C.loopGroup r.b))
    (hsep : ∀ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
      T.q.map.ker ≤ start.map.ker → r.GraphBoundary h W T.B) :
    ∃ T : r.Twisted W (A^k) (r.graphTensorWeight h (d*k)),
      r.GraphDeepChoice h W (d*k) start T := by
  obtain ⟨T,Q,H⟩ := (r.graphDeep_smooth h W hs hd).2.2 k hk he start
  exact ⟨T,H (hsep T Q.refines)⟩

/-- Even multiples work uniformly in arbitrary dimension as well. -/
theorem graphDeep_smooth_twice (hs : SmoothMarked h W d A η) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ T : r.Twisted W (A^(2*k)) (r.graphTensorWeight h (2*(d*k))),
      r.GraphReduction h W (2*(d*k)) start T ∧
      (r.GraphBoundary h W T.B → r.GraphDeepChoice h W (2*(d*k)) start T) := by
  rw [mul_left_comm 2 d k]
  exact (r.graphDeep_smooth h W hs hd).2.2 (2*k) (by positivity)
    (even_iff_exists_two_mul.mpr ⟨d*k,mul_left_comm d 2 k⟩) start

#print axioms graphTensorWeight_eq_slots
#print axioms graphP₀_le_weight
#print axioms gradeFrames_on_sheet
#print axioms Twisted.graphSectionModel
#print axioms Twisted.graphBoundary_curve
#print axioms graphBase_big_curve
#print axioms GraphReduction.with_boundary
#print axioms GraphReduction.on_curve
#print axioms GraphReduction.contraction_length
#print axioms GraphDeepChoice.pullback
#print axioms graphDeep_curve
#print axioms graphDeep_curve_twice
#print axioms graphDeep_unipotent_curve
#print axioms graphDeep_smooth
#print axioms graphDeep_smooth_of_separation
#print axioms graphDeep_smooth_twice

end SelectedFrame.Restriction
end Positive.Active
end
