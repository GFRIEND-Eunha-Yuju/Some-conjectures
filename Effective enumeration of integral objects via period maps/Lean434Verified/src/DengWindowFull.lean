import DengWindowSquare
import DengActiveIterate
import DengWindowBoundary
import DengGradeActive

/-! # The full and active logarithmic differentials of a weight window

At each successor use the very same three rank bounds for the quotient arrow
and its active lift. The last source is the entire last filtration step: we
precompose with its projection, and never invert that projection. The marked
line gives a nonzero initial map independently of the first differential.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.AlgebraicBlocks.AnalyticFlag
variable {Y : SchFT ℂ} {l : ℕ} (T : AnalyticFlag Y l)

/-- Identify the marked line with the last block, before projecting to a grade. -/
def markedLast : T.top.toMod.Equiv (T.block (Fin.last (l+1))) := by
  rw [T.block_last]
  exact T.identify

theorem markedLast_ne_zero (x : Y.ratPt) : T.markedLast.toHom ≠ 0 := by
  obtain ⟨B⟩ := (T.top.freeAt x).exists_basis
  intro hz
  apply B.ne_zero ()
  apply (T.markedLast x).injective
  rw [map_zero (T.markedLast x)]
  exact congrArg (fun w ↦ w.stalk x (B ())) hz

end Positive.Active.Deng.AlgebraicBlocks.AnalyticFlag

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

namespace Consecutive
variable {Z : SchFT ℂ} {n : ℕ} {D E : Set Z.X} (s : D ⊆ E)

/-- Keep the lift indexed by the very arrow it lifts, before specializing the
quotient sheaves to a period chart. -/
structure LiftedArrows (T : AnalyticFlag Z n) where
  full : T.Arrows E
  lifts : ∀ i : Fin (n+1), ActiveLift (Y := Z) (P := T.block i.succ)
    (B := T.block i.castSucc) s (full i)

def combine (R S : Fin (n+1) → ModSh.{0,0,0} (HolSheaf Z.ratPt)) (T : AnalyticFlag Z n)
    (src : ∀ i : Fin (n+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (n+1), T.block i.castSucc = S i) (t : Maps R S E)
    (a : ∀ i, ActiveLift (Y := Z) (P := R i) (B := S i) s (t i)) : LiftedArrows s T where
  full := assemble R S E T src dst t
  lifts := assemble_lift s R S T src dst t a
end Consecutive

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

/-- Consecutive differentials on the actual quotients, including the top one. -/
def windowGradeArrows (i : Fin (l+1)) :=
  X.r.gradeArrow h X.T.B (j + (i.succ.val : ℤ)) (X.weight_upper h j hb ht i.succ)
    (X.weight_bound h j hb i.succ) (X.weight_lower h j hb i)

def windowGradeLifts (i : Fin (l+1)) :=
  X.r.gradeActive h X.T.B (j + (i.succ.val : ℤ)) (X.weight_upper h j hb ht i.succ)
    (X.weight_bound h j hb i.succ) (X.weight_lower h j hb i)

/-- Use the same grade families and the same projections as `windowArrows`.
This computes both arrows before passing to the iterates. -/
def windowPair :=
  Consecutive.combine (Z := Z₁) (n := l) (D := D₁) (E := Δ₁) X.windowSubset
    (fun i => (𝒢) (j + (i.succ.val : ℤ))) (fun i => (𝒢) (j + (i.succ.val : ℤ) - 1))
    (T₀) (X.srcFamily h j hb ht) (X.weight_target h j hb ht)
    (X.windowGradeArrows h j hb ht) (X.windowGradeLifts h j hb ht)

/-- Full-boundary arrows on the flag itself, not on a replacement quotient flag. -/
abbrev windowFull := (X.windowPair h j hb ht).full
abbrev windowActiveLift := (X.windowPair h j hb ht).lifts

/-- The same assembly on the smaller divisor, using the selected lifts. -/
def windowActive : (T₀).Arrows D₁ :=
  ActiveLift.smallArrows (T := T₀) (θ := X.windowFull h j hb ht) X.windowSubset
    (X.windowActiveLift h j hb ht)

local notation "θ₁" => X.windowFull h j hb ht
local notation "θ₀" => X.windowActive h j hb ht
local notation "a₁" => X.windowActiveLift h j hb ht

theorem windowActive_glue (i : Fin (l+1)) :
    (activeTensor X.windowSubset ((T₀).block i.castSucc)).comp (θ₀ i).glue = (θ₁ i).glue :=
  (a₁ i).lift

section Iterates
variable {N : ModSh.{0,0,0} (HolSheaf X.T.B.Z.ratPt)} {r : Fin (l+2)}
  (u : N.Hom ((X.weightFlag h j hb ht).block r))

theorem window_iterate (k : ℕ) :
    (activeTensorPow X.windowSubset ((T₀).block (iterIndex r k)) k).comp
      (arrowIterate (θ₀) u k) = arrowIterate (θ₁) u k :=
  ActiveLift.iterate (T := T₀) (θ := θ₁) X.windowSubset (a₁) u k

theorem window_iterate_ker (k : ℕ) :
    (arrowIterate (θ₀) u k).ker = (arrowIterate (θ₁) u k).ker :=
  ActiveLift.iterate_ker (T := T₀) (θ := θ₁) X.windowSubset (a₁) X.T.B.active_snc X.windowSNC u k

theorem window_iterate_eq_zero_iff (k : ℕ) :
    arrowIterate (θ₀) u k = 0 ↔ arrowIterate (θ₁) u k = 0 :=
  ActiveLift.iterate_eq_zero_iff (T := T₀) (θ := θ₁) X.windowSubset (a₁)
    X.T.B.active_snc X.windowSNC u k

theorem window_exists_common_last (hu : u ≠ 0) :
    ∃ k ≤ r.val, arrowIterate (θ₀) u k ≠ 0 ∧ arrowIterate (θ₁) u k ≠ 0 ∧
      ∀ n, k < n → arrowIterate (θ₀) u n = 0 ∧ arrowIterate (θ₁) u n = 0 :=
  ActiveLift.exists_common_last (T := T₀) (θ := θ₁) X.windowSubset (a₁)
    X.T.B.active_snc X.windowSNC u hu
end Iterates

local notation "ι₀" => ModSh.Equiv.toHom (AnalyticFlag.markedLast (T₀))

/-- Starting at the marked line needs no additional nonvanishing assumption.
The common last order may be zero if the first differential kills this line. -/
theorem window_top_common_last :
    ∃ k ≤ l+1, arrowIterate (θ₀) (ι₀) k ≠ 0 ∧ arrowIterate (θ₁) (ι₀) k ≠ 0 ∧
      ∀ n, k < n → arrowIterate (θ₀) (ι₀) n = 0 ∧ arrowIterate (θ₁) (ι₀) n = 0 :=
  X.window_exists_common_last h j hb ht (r := Fin.last (l+1)) (ι₀)
    ((T₀).markedLast_ne_zero (Exists.choose ht))

#print axioms AnalyticFlag.markedLast_ne_zero
#print axioms windowGradeArrows
#print axioms windowGradeLifts
#print axioms windowPair
#print axioms windowFull
#print axioms windowActiveLift
#print axioms windowActive
#print axioms windowActive_glue
#print axioms window_iterate
#print axioms window_iterate_ker
#print axioms window_iterate_eq_zero_iff
#print axioms window_exists_common_last
#print axioms window_top_common_last
end Positive.Active.SelectedFrame.SectionModel
end
