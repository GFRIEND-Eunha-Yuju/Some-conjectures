import DengWindowAssembly
import DengActiveLift

/-! # The square for the consecutive small-boundary maps

The final precomposition and the transport to the previous block preserve
factorisation through the smaller logarithmic cotangent sheaf. No surjectivity
of the projection from the highest filtration step is needed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.SelectedFrame.SectionModel.Consecutive
open Deng Deng.AlgebraicBlocks Deng.BlockRead Deng.AlgebraicBlocks.VBAlgebraize
variable {Z : SchFT ℂ} {n : ℕ} {D E : Set Z.X} (s : D ⊆ E)
local notation "Ω" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π E)
local notation "Ω₀" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π D)
variable {P Q B C : ModSh.{0,0,0} (HolSheaf Z.ratPt)}

theorem transport_square (src : Q.Hom P) (dst : C = B)
    (t : LocalArrow P (B.tensor Ω)) (u : LocalArrow P (B.tensor Ω₀))
    (h : (activeTensor s B).comp u.glue = t.glue) :
    (activeTensor s C).comp ((u.precompose src).retarget
      (congrArg (fun N => ModSh.tensor N Ω₀) dst)).glue =
      ((t.precompose src).retarget (congrArg (fun N => ModSh.tensor N Ω) dst)).glue := by
  subst C
  change (activeTensor s B).comp (u.precompose src).glue = (t.precompose src).glue
  refine ModSh.Hom.ext (funext fun x => LinearMap.ext fun v => ?_)
  rw [ModSh.Hom.comp_stalk, LinearMap.comp_apply, u.precompose_glue, t.precompose_glue]
  exact congrArg (fun w => w.stalk x (src x v)) h

variable (R S : Fin (n+1) → ModSh.{0,0,0} (HolSheaf Z.ratPt)) (T : AnalyticFlag Z n)
    (src : ∀ i : Fin (n+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (n+1), T.block i.castSucc = S i)

theorem assemble_square (t : Maps R S E) (u : Maps R S D)
    (h : ∀ i, (activeTensor s (S i)).comp (u i).glue = (t i).glue) (i : Fin (n+1)) :
    (activeTensor s (T.block i.castSucc)).comp (assemble R S D T src dst u i).glue =
      (assemble R S E T src dst t i).glue :=
  transport_square s (src i) (dst i) (t i) (u i) (h i)

/-- A lift of the assembled arrow with its exact source and target. -/
def assemble_lift (t : Maps R S E)
    (a : ∀ i, ActiveLift (Y := Z) (P := R i) (B := S i) s (t i)) (i : Fin (n+1)) :
    ActiveLift (Y := Z) (P := T.block i.succ) (B := T.block i.castSucc) s
      (assemble R S E T src dst t i) where
  small := assemble R S D T src dst (fun i => (a i).small) i
  lift := assemble_square s R S T src dst t (fun i => (a i).small) (fun i => (a i).lift) i

#print axioms transport_square
#print axioms assemble_square
#print axioms assemble_lift
end Positive.Active.SelectedFrame.SectionModel.Consecutive
end
