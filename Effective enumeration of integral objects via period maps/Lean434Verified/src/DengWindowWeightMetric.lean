import DengWindowReadMetric

/-! # Intrinsic inverse determinant on an actual weight window

The pairing is the Hilbert quotient metric even at the last position of
an iterate. The algebraic submodule, the matched differential and the
projection read by the metric are unchanged throughout. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Deng.AlgebraicBlocks Deng.BlockRead Higgs PathGeneration.LocalSystem OrderComparison Restriction
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
  (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ
local notation "T₀" => X.weightFlag h j hb ht

local notation "𝒢" => X.r.generalGrade h X.T.B
set_option backward.isDefEq.respectTransparency true
open Module
local notation "E₀" => (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "k₀" => finrank ℂ E₀
local notation "a₀" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "M₀" => X.r.markedModel h a₀
local notation "θ₀" => X.windowActive h j hb ht
local notation "K₀" => logCotangent X.T.B.Z.π D₁
attribute [local irreducible] Restriction.generalChart Restriction.generalSystem
open SatSingular SatSingular.GramImage SatSingular.GramTransition
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "ρ₀" => X.weightSource h j hb ht
local notation "g₀" => X.r.generalGradeGram h X.T.B
open OAI.NumberTheory.Vojta.Geometry.Volume OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open TorsionDet KernelSym SatPositive Kahler SatSingular.GramBound
local notation "𝒜" => X.r.generalSystem h X.T.B
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "ι₀" => X.r.generalFlag_succ h X.T.B

local notation "ℛ" => X.windowRead h j hb ht
theorem window_weight
    {N L₂ B : ModSh.{0,0,0} X.T.B.Z.X.𝒪} {t r : ℕ}
    {θ : N.Hom (L₂.tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor))}
    (W : Matched (Y := X.T.B.Z) (l := l) (M := K₀) (E := N) (N := L₂)
      (X.weightFlag h j hb ht).block (fun i ↦ (X.windowActive h j hb ht i).glue) t θ)
    (e : B.Hom N) (A : N.Sub) (hB : B.FT) (hr : genericRank B = r) (hN : N.VB)
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) (he : e.range = A) (hk : A ≤ θ.ker)
    (hi : X.WindowRank h j hb ht W.index W.u A r) :
    (∀ y : (Z₁).ratPt, y.val.support ∉ Δ₁ → Good (frames ((Z₁).holLine cxPt ((detLine X.T.B.Z.π hB hr)⁻¹))) (GramBound.weight W.u (X.windowRead h j hb ht W.index) (plucker X.T.B.Z.π hB hr hN e)) y) ∧
      SlowAtEdge Δ₁ ((detLine X.T.B.Z.π hB hr)⁻¹) (GramBound.weight W.u (X.windowRead h j hb ht W.index) (plucker X.T.B.Z.π hB hr hN e)) := by
  have hm := X.windowRead_marked h j hb ht W.index hj
  refine projected_weight (Z := Z₁) (D := Δ₁) (k := k₀) (𝒜)
    (l := l) (r := r) (t := t) (N := N) (E := B) (L := L₂) (V := Cn k₀) (U := X.r.V)
    (K := K₀) (θ := θ) (A := (T₀).block) (d := fun i ↦ ((θ₀) i).glue)
    (P := (𝒫) (j + (W.index.val : ℤ) + 1)) (Q := (𝒫) (j + (W.index.val : ℤ)))
    ((ι₀) (j + (W.index.val : ℤ))) W ((ρ₀) W.index) (M₀) (j + (W.index.val : ℤ))
    e A hB hr hN he hk hi ?_
  intro z
  specialize hm z
  exact hm

/-- A single twist works simultaneously for every power. The remaining
boundary tests concern only positive-dimensional reduced closed strata. -/
theorem window_generated
    {N L₂ B : ModSh.{0,0,0} X.T.B.Z.X.𝒪} {t r : ℕ}
    {θ : N.Hom (L₂.tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor))}
    (W : Matched (Y := X.T.B.Z) (l := l) (M := K₀) (E := N) (N := L₂)
      (X.weightFlag h j hb ht).block (fun i ↦ (X.windowActive h j hb ht i).glue) t θ)
    (e : B.Hom N) (A : N.Sub) (hB : B.FT) (hr : genericRank B = r) (hN : N.VB)
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) (he : e.range = A) (hk : A ≤ θ.ker)
    (hi : X.WindowRank h j hb ht W.index W.u A r)
    (hp : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap ((detLine X.T.B.Z.π hB hr)⁻¹))) :
    ∃ T : (Z₁).X.Line, ∀ n : ℕ, (T * ((detLine X.T.B.Z.π hB hr)⁻¹) ^ n).GloballyGenerated := by
  have hw := X.window_weight h j hb ht W e A hB hr hN hj he hk hi
  exact generated_of_strata (𝒜).snc.isClosed (𝒜).snc.isCartier hw.1 hw.2 hp

/-- In particular a finite complement requires no boundary positivity input. -/
theorem window_generated_finite
    {N L₂ B : ModSh.{0,0,0} X.T.B.Z.X.𝒪} {t r : ℕ}
    {θ : N.Hom (L₂.tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor))}
    (W : Matched (Y := X.T.B.Z) (l := l) (M := K₀) (E := N) (N := L₂)
      (X.weightFlag h j hb ht).block (fun i ↦ (X.windowActive h j hb ht i).glue) t θ)
    (e : B.Hom N) (A : N.Sub) (hB : B.FT) (hr : genericRank B = r) (hN : N.VB)
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) (he : e.range = A) (hk : A ≤ θ.ker)
    (hi : X.WindowRank h j hb ht W.index W.u A r) (hd : (Δ₁).Finite) :
    ∃ T : (Z₁).X.Line, ∀ n : ℕ, (T * ((detLine X.T.B.Z.π hB hr)⁻¹) ^ n).GloballyGenerated :=
  X.window_generated h j hb ht W e A hB hr hN hj he hk hi
    (fun _ _ _ hsub hinf ↦ (hinf (hd.subset hsub)).elim)

#print axioms window_weight
#print axioms window_generated
#print axioms window_generated_finite
end Positive.Active.SelectedFrame.SectionModel
end
