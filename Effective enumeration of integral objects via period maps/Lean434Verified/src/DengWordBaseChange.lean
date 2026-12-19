import DengWordSeparation
import DengAlgebraicBlocks

/-! # Base change of the tests for an ordered Higgs word

A morphism from an algebraic line is tested on its stalk generator `1`.
Corestriction of the analytic test is along the very comparison used for
that morphism; in particular no choice of compatible analytic bases occurs.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000
namespace Positive.Active.Deng.WordRead
open BlockRead AlgebraicBlocks
variable {Y : SchFT ℂ} {E N : ModSh.{0,0,0} Y.X.𝒪}
    {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt

/-- Every complex-valued test of the algebraic stalk over the residue map
extends to the holomorphic stalk, using the base change isomorphism. -/
theorem read_surjective {u : ModSh.Map φ E F} (hu : u.IsBC) (x : Y.ratPt) :
    Function.Surjective (read (V := ℂ) u x) := by
  intro a
  let := Module.compHom ℂ (fibreEval x)
  let b : E ((TopSite.map (Scheme.Hom.anSupport Y.π cxPt)).pt x) →ₛₗ[(φ) x] ℂ :=
    { toFun := a
      map_add' := map_add a
      map_smul' := by
        intro t v
        rw [map_smulₛₗ]
        exact congrArg (fun r : ℂ ↦ r • a v) (Y.π.value_anHolMap x t).symm }
  let f := (hu x).lift b
  let c : F x →ₛₗ[fibreEval x] ℂ :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun t v ↦ f.map_smul t v }
  refine ⟨c,LinearMap.ext fun v ↦ ?_⟩
  exact (hu x).lift_apply b v

theorem read_pair (u : ModSh.Map φ E F) (v : ModSh.Map φ N G) (x : Y.ratPt)
    (a : F x →ₛₗ[fibreEval x] V) (d : G x →ₛₗ[fibreEval x] ℂ) (z : (E.tensor N) x.val.support) :
    pair (read u x a) (read v x d) z = pair a d ((u.tensor v) x z) := by
  change E x.val.support ⊗[Y.X.𝒪 x.val.support] N x.val.support at z
  induction z with
  | tmul w t =>
    exact (pair_tmul (read u x a) (read v x d) w t).trans
      ((congrArg (pair a d) (u.tensor_tmul v x w t)).trans (pair_tmul a d _ _)).symm
  | add w t hw ht => rw [map_add,map_add,map_add,hw,ht]

/-- Comparison of a single square, without choices at adjacent degrees. -/
theorem read_square {B : ModSh.{0,0,0} Y.X.𝒪} {C : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {u : ModSh.Map φ E F} (hu : u.IsBC) (v : ModSh.Map φ N G) (j : ModSh.Map φ B C)
    (θ : E.Hom (N.tensor B)) (θ' : F.Hom (G.tensor C))
    (hθ : hu.baseChange (v.tensor j) θ = θ') (x : Y.ratPt)
    (a : F x →ₛₗ[fibreEval x] V) (b : G x →ₛₗ[fibreEval x] V)
    (d : C x →ₛₗ[fibreEval x] ℂ) (A : Module.End ℂ V)
    (h : ∀ t, pair b d (θ' x t) = A (a t)) (w : E x.val.support) :
    pair (read v x b) (read j x d) (θ x.val.support w) = A (read u x a w) := by
  subst θ'
  exact (read_pair v j x b d _).trans ((congrArg (pair b d)
    (hu.baseChange_apply (v.tensor j) θ x w).symm).trans (h _))

/-- For line inputs it suffices to test the algebraic stalk generator. -/
theorem from_one {L : Y.X.Line} (u : ModSh.Map φ E F) (v : ModSh.Map φ N G)
    (f : L.toMod.Hom (E.tensor N)) (x : Y.ratPt)
    (a : F x →ₛₗ[fibreEval x] V) (d : G x →ₛₗ[fibreEval x] ℂ)
    (hz : pair (read u x a) (read v x d) (f x.val.support (1 : Y.X.𝒪 x.val.support)) = 0)
    (w : (Y.holLine cxPt L).toMod x) :
    pair a d ((((φ).isBC_mapLine L).baseChange (u.tensor v) f) x w) = 0 := by
  let f' := ((φ).isBC_mapLine L).baseChange (u.tensor v) f
  have hh : pair a d (f' x ((φ) x 1)) = 0 :=
    (congrArg (pair a d) (((φ).isBC_mapLine L).baseChange_apply (u.tensor v) f x (1 : Y.X.𝒪 x.val.support))).trans
      ((read_pair u v x a d _).symm.trans hz)
  rw [map_one] at hh
  change (𝓐) x at w
  have he : w = (w : (𝓐) x) • (1 : (𝓐) x) := (mul_one _).symm
  change pair a d (f' x w) = 0
  rw [he,map_smul,map_smulₛₗ,hh,smul_zero]
end Positive.Active.Deng.WordRead
end
