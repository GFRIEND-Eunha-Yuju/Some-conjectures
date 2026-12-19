import TestHigher52Graph

/-! Return to the marked input.  We preserve the witnesses of the original
order (including the analytic gluing identities and cleared tensor), and
resolve precisely its terminal inclusion in the ambient graded piece. -/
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
set_option maxHeartbeats 850000
set_option maxRecDepth 6144
set_option Elab.async false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 250000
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
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Saturated
open Deng.SatSingular GramTransition GramImage OpenRank
open Deng.SatSingular.GramBound
variable {r h W} {n l m : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
section MatchedData
set_option backward.isDefEq.respectTransparency true
variable {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hl : (Chain.ofGrading C).p₀ ≤ l)
    (hv : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "R₁" => T.lastRank C i hi hl hv
local notation "D₁" => T.lastSatDet C i hi hl hv
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (T.lastInclusion C i hi hl hv)
local notation "S₁" => saturation (e₁)
local notation "j₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) (ModSh.Sub.subtype (T.lastSaturation C i hi hl hv))
local notation "hN" => SatKernel.graded_piece_vb_all C hv k₁
set_option quotPrecheck false in
local notation "hE" => (T.lastSaturation_fp C i hi hl hv).ft
local notation "hr₁" => T.lastSaturation_rank C i hi hl hv

open Deng.SatSingular.ResolveRank44
open Deng.Higher52
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
/-- Keep dependent stalk and rank arguments out of the elaboration of
    the large existential below. No extra witness is quantified here. -/
def LastStrictImage : Prop :=
  ResolvedImage T.B.Z.π (hN) (hE) (hr₁) (j₁) (θ₁) (T.lastDet C i hi hl hv)

end MatchedData
end Saturated
open Filter
open Deng.SatSingular OAI.NumberTheory.Vojta.Geometry.Numerical
section
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "𝒦" => logCotangent T.B.Z.π Δ
local notation "φ" => T.B.Z.π.anHolMap cxPt
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
local notation "Λ" => T.B.μ.hom.lineMap D
local notation "H₀" => r.readingHiggs h T.B n
local notation "Q₁" => T.B.twist D l

open Deng.Higher52
set_option maxRecDepth 6144
set_option backward.isDefEq.respectTransparency true

/-- The marked word and the resolved strict subbundle live on one chain.
`U` and `S` are fixed before choosing any ideal or modification. -/
def WithStrictImage (a : ℕ) (U S : T.B.Z.X.Line) : Prop :=
  ∃ (m : ℕ) (_ : r.graphP₀ h n = m + 1)
      (A : ∀ j : Fin (m+2), Realization (ℛ j.val).toMod)
      (f : ∀ j : Fin (m+1), (A j.succ).alg.Hom ((A j.castSucc).alg.tensor (𝒦)))
      (N : T.B.Z.X.Line) (j : (Λ).toMod.Hom N.toMod)
      (u : N.toMod.Hom (A (Fin.last (m+1))).alg) (hi : u.comp j ≠ 0),
      r.GradeWeightFrames h W T.B n N ∧ j ≠ 0 ∧
      (∀ y, Function.Injective (j y)) ∧
      (∀ p : Off (T.B.μ.hom ⁻¹' W.edge), Function.Bijective (j p.val.val.support)) ∧
      (∀ j : Fin (m+1), (A j.succ).bc.baseChange ((A j.castSucc).u.tensor ((φ).unitMod (𝒦))) (f j) =
        ((adjacent_log_actions (r := r) (h := h) (T := T) (n := n) j).toLocalArrow T.B.active_snc).glue) ∧
      (∀ y, Function.Injective (u y)) ∧ u.range = saturation u ∧
      (∀ y, Module.IsTorsionFree (T.B.Z.X.𝒪 y) (u.range.quotient y)) ∧
      let i := u.comp j
      let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
      let C := Chain.ofGrading B
      let k := C.lastOrder i hi
      C.p₀ = r.graphP₀ h n ∧ ∃ hlen : C.p₀ ≤ l, C.Last i k ∧
      (∀ a, C.κ i a = 0 ↔ ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ y : 𝓟, r.markedSpan h T.B n k y ≠ ⊥) ∧
      (∀ (y : 𝓟) (u : Tg y.val.val), r.markedSpan h T.B n k y ≤ LinearMap.ker ((H₀) y u)) ∧
      (∀ a, k < a → ∀ y : 𝓟, r.markedSpan h T.B n a y = ⊥) ∧
      (∃ u, C.Cleared i T.B.active_snc l k u) ∧
      ∃ hv : (C.piece C.p₀).VB, a = T.lastRank B i hi hlen hv ∧
        U = T.lastDet B i hi hlen hv ∧ S = T.lastSatDet B i hi hlen hv ∧
        LastStrictImage (T := T) B i hi hlen hv

variable {a : ℕ} {U S : T.B.Z.X.Line}

/-- No new input to `AtOrder`; the full strict bundle comparison is constructed. -/
theorem AtOrder.strict_image (ho : AtOrder (h := h) (T := T) (n := n) a U S) :
    WithStrictImage (h := h) (T := T) (n := n) a U S := by
  obtain ⟨m,hm,A,f,N,j,u,hi,hg,hj,hji,hjb,hf,hui,hs,ht,hc,hl,hk,hw,hn,hker,hz,hcl,hv,er,eu,es⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  exact ⟨m,hm,A,f,N,j,u,hi,hg,hj,hji,hjb,hf,hui,hs,ht,hc,hl,hk,hw,hn,hker,hz,hcl,hv,er,eu,es,
    graphLast_resolved_image (T := T) B (u.comp j) hi hl hv⟩

#print axioms AtOrder.strict_image
end

/-- Actual consumer, starting before selection of a marked order. -/
theorem endpoint_with_strict_image (start : FiniteImage (F.C.loopGroup r.b)) (cutoff : ℕ) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∃ T : r.Twisted W D (r.graphP₀ h n),
        T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S ∧
          WithStrictImage (h := h) (T := T) (n := n) a U S := by
  obtain ⟨n,D,hn,hp,he,hD,hb,T,h1,hk,a,U,S,ho⟩ := r.endpoint_at_length h W start cutoff
  exact ⟨n,D,hn,hp,he,hD,hb,T,h1,hk,a,U,S,ho,ho.strict_image⟩

#print axioms endpoint_with_strict_image
end SelectedFrame.Restriction
end Positive.Active
end
