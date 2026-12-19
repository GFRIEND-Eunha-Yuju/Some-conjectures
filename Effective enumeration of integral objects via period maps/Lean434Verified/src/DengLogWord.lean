import DengWordDetection

/-! # Actual ordered products detect the descended graded iterates

The input comparison involves only the adjacent logarithmic arrows. No
assumption of generic injectivity, generation by Higgs tensors, or a test
for zero morphisms is needed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
namespace Positive.Active.Deng.WordRead
open BlockRead AlgebraicBlocks FilteredReadings FilteredReadings.Coframe Higgs
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} (hD : SNC Y.π D)
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
local notation "φ" => Y.π.anHolMap cxPt
local notation "M" => logCotangent Y.π D
local notation "P" => OffOn D U

def tangent (p : P) (u : Tg p.val.val) : M p.val.val.val.support →ₛₗ[p.val.val.val.evalOs] ℂ :=
  read ((φ).unitMod M) p.val.val (logFibre hD p.val.property u)

theorem tangent_surjective (p : P) : Function.Surjective (tangent hD p) :=
  (read_surjective ((φ).isBC_unitMod M) p.val.val).comp (logFibre_surjective hD p.val.property)

section Square
variable {B B' : FilteredReadings D U ι E H} {A : ∀ p : OffOn D U, Tg p.val.val →ₗ[ℂ] Module.End ℂ E}

theorem square (R : Realization B.toMod) (R' : Realization B'.toMod) (h : LocallyActs B B' A)
    (f : R.alg.Hom (R'.alg.tensor M))
    (hf : R.bc.baseChange (R'.u.tensor ((φ).unitMod M)) f = (h.toLocalArrow hD).glue)
    (p : P) (u : Tg p.val.val) (w : R.alg p.val.val.val.support) :
    pair (read R'.u p.val.val (B'.offLinear p)) (tangent hD p u) (f p.val.val.val.support w) =
      A p u (read R.u p.val.val (B.offLinear p) w) :=
  read_square R.bc R'.u ((φ).unitMod M) f _ hf p.val.val (B.offLinear p) (B'.offLinear p)
    (logFibre hD p.val.property u) (A p u) (fun t ↦ h.glue_value hD p t u) w
end Square

variable [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    {l : ℕ} (B : Fin (l+2) → FilteredReadings D U ι E H)
    (R : ∀ j, Realization (B j).toMod)
    (A : ∀ p : OffOn D U, Tg p.val.val →ₗ[ℂ] Module.End ℂ E)
    (h : ∀ j : Fin (l+1), LocallyActs (B j.succ) (B j.castSucc) A)
    (f : ∀ j : Fin (l+1), (R j.succ).alg.Hom ((R j.castSucc).alg.tensor (logCotangent Y.π D)))
    (hf : ∀ j : Fin (l+1), (R j.succ).bc.baseChange ((R j.castSucc).u.tensor ((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D))) (f j) =
        ((h j).toLocalArrow hD).glue)
local notation "jtop" => Fin.last (l+1)
include hf in
theorem log_κ_iff {L : Y.X.Line} (i : L.toMod.Hom (R jtop).alg) (k : ℕ) (hk : k ≤ (Chain.ofGrading (gradingOfBlocks (fun j ↦ (R j).alg) (fun j ↦ (R j).vb) f)).p₀) :
    (Chain.ofGrading (gradingOfBlocks (fun j ↦ (R j).alg) (fun j ↦ (R j).vb) f)).κ i k = 0 ↔ ∀ (p : P) (s : List (Tg p.val.val)), s.length = k →
      (s.map (fun v ↦ A p v)).prod
        ((B jtop).offLinear p ((R jtop).u p.val.val (i p.val.val.val.support (1 : Y.X.𝒪 p.val.val.val.support)))) = 0 := by
  refine κ_iff (x := fun p : P ↦ p.val.val.val.support) (σ := fun p ↦ p.val.val.val.evalOs)
    (T := fun p ↦ Tg p.val.val) (tangent hD) (fun p v ↦ A p v) (fun j ↦ (R j).alg)
    (fun j ↦ (R j).vb) f (fun j p ↦ read (R j).u p.val.val ((B j).offLinear p))
    (fun j ↦ square hD (R j.succ) (R j.castSucc) (h j) (f j) (hf j))
    (fun p ↦ tangent_surjective hD p) (logCotangent_vb hD) i k hk ?_
  exact fun j g ↦ detect (C := B j) (R j) (power_vb (logCotangent_vb hD) k) g
end Positive.Active.Deng.WordRead
end
