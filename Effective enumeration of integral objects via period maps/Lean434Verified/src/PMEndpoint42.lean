import PMReal42
import GenusTerminalCone40
/-! # The actual image and saturation of the terminal arrow

Keep the whole rounded factorization when naming both determinant lines.  The
open numerical test is on the image, so that the full divisorial difference
between image and saturation is available as credit. -/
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
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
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

/-- An equality of the actual data, with no positivity test. In particular
`U` is not an arbitrary line admitting a map from the exterior power. -/
def AtOrder (a : ℕ) (U S : T.B.Z.X.Line) : Prop :=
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
        U = T.lastDet B i hi hlen hv ∧ S = T.lastSatDet B i hi hlen hv

local notation "Act" => AtOrder (h := h) (T := T) (n := n)

theorem exists_atOrder (hr : RoundedOrder (h := h) (T := T) (n := n)) :
    ∃ a U S, Act a U S := by
  obtain ⟨m,hm,A,f,N,j,u,hi,hg,hj,hji,hjb,hf,hui,hs,ht,hc,hl,hk,hw,hn,hker,hz,hcl,hv,_⟩ := hr
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  exact ⟨T.lastRank B (u.comp j) hi hl hv,T.lastDet B (u.comp j) hi hl hv,
    T.lastSatDet B (u.comp j) hi hl hv,m,hm,A,f,N,j,u,hi,hg,hj,hji,hjb,hf,hui,hs,ht,hc,hl,
    hk,hw,hn,hker,hz,hcl,hv,rfl,rfl,rfl⟩

variable {a : ℕ} {U S : T.B.Z.X.Line}

/-- Consequences for the very same pair. -/
theorem AtOrder.geometry (ho : Act a U S) : 0 < a ∧ Eff (S / U) ∧
    (Big (Q₁ ^ a / U) → Big (canonical T.B.Z.π) ∧ r.HasSheet) := by
  obtain ⟨m,_,A,f,N,j,u,hi,_,_,_,_,_,_,_,_,_,hl,_,_,_,_,_,_,hv,rfl,rfl,rfl⟩ := ho
  let B := gradingOfBlocks (fun j ↦ (A j).alg) (fun j ↦ (A j).vb) f
  refine ⟨T.lastRank_pos B (u.comp j) hi hl hv,T.lastSatDet_div_lastDet B (u.comp j) hi hl hv,?_⟩
  intro hb
  have hb' := T.big_of_residual B (u.comp j) hi hl hv hb
  exact ⟨hb',T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,hb'⟩

/-- A non-strict numerical test on **any** auxiliary correction
`E` dominated by the saturation defect. Only one power of `Q` is reserved. -/
theorem AtOrder.with_credit (ho : Act a U S) {E : T.B.Z.X.Line}
    (hE : Approximable (S / U / E)) {d : ℕ} (hd : 0 < d)
    (hs : Approximable (Q₁ ^ (a*d-1) / (S/E)^d)) :
    Big (canonical T.B.Z.π) ∧ r.HasSheet := by
  obtain ⟨ha,_,hb⟩ := ho.geometry
  apply hb
  by_contra hn
  obtain ⟨Φ,hΦ,_,hf,hu,_⟩ := residual_separator (Z := T.B.Z) T.two_big.1 hn
  have h₁ := hf _ hE
  have h₂ := hf _ hs
  rw [numClass_div T.B.Z.π,numClass_div T.B.Z.π,map_sub,map_sub] at h₁
  rw [numClass_div T.B.Z.π,numClass_pow T.B.Z.π,numClass_pow T.B.Z.π,numClass_div T.B.Z.π,
      map_sub,map_nsmul,map_nsmul,map_sub,nsmul_eq_mul,nsmul_eq_mul,hΦ,mul_one] at h₂
  have h₃ : ((a*d-1 : ℕ) : ℝ) < (a : ℝ)*d := by
    exact_mod_cast Nat.sub_lt (Nat.mul_pos ha hd) one_pos
  have h₄ : (a : ℝ) ≤ Φ (numClass S) - Φ (numClass E) := by linarith only [h₁,hu]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α := ℝ) d)]

end

/-- One actual order, at *exactly* the marked length, on a refinement of the
input finite quotient. There is no additional degree, model or slope assumption. -/
theorem endpoint_at_length (start : FiniteImage (F.C.loopGroup r.b)) (cutoff : ℕ) :
    ∃ (n : ℕ) (D : W.T.X.Line), cutoff ≤ n ∧ 0 < n ∧ Even n ∧ BasePower h W n D ∧
      Big (D / boundaryLine W.edge) ∧ ∃ T : r.Twisted W D (r.graphP₀ h n),
        T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
        ∃ a U S, AtOrder (h := h) (T := T) (n := n) a U S := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (r.realized_deep_from_periods h W)
  let n := (k + cutoff) + (k + cutoff)
  have he : Even n := ⟨_,rfl⟩
  obtain ⟨D,hn,hD,hb,hT⟩ := hk n (by unfold n; omega) he
  obtain ⟨T,hs,hker,_,_,_,hr,_⟩ := hT _ le_rfl start
  exact ⟨n,D,by unfold n; omega,hn,he,hD,hb,T,hs,hker,exists_atOrder hr⟩

#print axioms exists_atOrder
#print axioms AtOrder.geometry
#print axioms AtOrder.with_credit
#print axioms endpoint_at_length
end SelectedFrame.Restriction
end Positive.Active
end
