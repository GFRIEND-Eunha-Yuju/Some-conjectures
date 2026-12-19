import DengMarkedBlocks

/-! # Reading the actual last Higgs arrow on analytic stalks

The index is measured downwards in the chain but upwards in the finite
list.  The induction below keeps the two indices synchronized, including
the bottom zero differential. Evaluation and contraction take place at the
same complex point.  No flatness of the saturation at that point is assumed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Deng
open Higgs
section Induction
variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh.{0,0,0} X.𝒪} {l : ℕ}
  (P : Fin (l+2) → ModSh.{0,0,0} X.𝒪) (hP : ∀ j, (P j).VB)
  (θ : ∀ j : Fin (l+1), (P j.succ).Hom ((P j.castSucc).tensor M))
local notation "C₁" => Chain.ofGrading (gradingOfBlocks P hP θ)

/-- Eliminate every in-range outgoing arrow without casting its stalks.
In particular this applies at `lastOrder`, which need not be the bottom. -/
theorem on_block_arrow (k : ℕ) (hk : k ≤ (C₁).p₀)
    (R : ∀ E F : ModSh.{0,0,0} X.𝒪, E.Hom (F.tensor M) → Prop)
    (endpt : k = l+1 → R (P 0) (P 0) 0)
    (step : ∀ j : Fin (l+1), j.val + k = l → R _ _ (θ j)) :
    R _ _ ((C₁).θ k) := by
  induction l generalizing k with
  | zero =>
    change k ≤ 1 at hk
    cases k with
    | zero => exact step 0 rfl
    | succ k =>
      have : k = 0 := by omega
      subst k
      exact endpt rfl
  | succ l ih =>
    cases k with
    | zero => exact step (Fin.last (l+1)) rfl
    | succ k =>
      exact ih (fun j => P j.castSucc) (fun j => hP j.castSucc) (fun j => θ j.castSucc)
        k (Nat.le_of_succ_le_succ hk) (fun h => endpt (congrArg Nat.succ h))
        (fun j h => step j.castSucc (congrArg Nat.succ h))
end Induction

namespace BlockRead
variable {Y : SchFT ℂ} {E N : ModSh.{0,0,0} Y.X.𝒪}
  {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "φ" => Y.π.anHolMap cxPt
abbrev fibreEval (x : Y.ratPt) : (HolSheaf Y.ratPt) x →+* ℂ :=
  (HolRing.value (A := HolOs x)).toRingHom

/-- Read an analytic fibre coordinate on algebraic stalks; the resulting
semilinearity is for evaluation, not for a chosen coefficient field. -/
def read (u : ModSh.Map φ E F) (x : Y.ratPt)
    (a : F x →ₛₗ[fibreEval x] V) :
    E x.val.support →ₛₗ[x.val.evalOs] V where
  toFun w := a (u x w)
  map_add' w z := by simp only [map_add]
  map_smul' r w := by
    rw [map_smulₛₗ,map_smulₛₗ]
    exact congrArg (fun t : ℂ => t • a (u x w)) (Y.π.value_anHolMap x r)

/-- The span is over germs, *before* evaluating. This is meaningful even
at a singular point of the image sheaf. -/
def localImage (u : ModSh.Map φ E F) (x : Y.ratPt) (S : E.Sub) :
    Submodule ((HolSheaf Y.ratPt) x) (F x) :=
  Submodule.span ((HolSheaf Y.ratPt) x) (Set.range (fun w : S.stalk x.val.support => u x w.val))

theorem read_span (u : ModSh.Map φ E F) (x : Y.ratPt)
    (a : F x →ₛₗ[fibreEval x] V) (S : E.Sub) :
    Submodule.span ℂ (a '' (localImage u x S : Set (F x))) =
      Submodule.span ℂ (Set.range fun w : S.stalk x.val.support => read u x a w.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    change a s ∈ Submodule.span ℂ _
    induction hs using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w,rfl⟩ := h
      exact Submodule.subset_span ⟨w,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
    | smul _ _ _ hi => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hi
  · exact Submodule.span_mono (by
      rintro _ ⟨w,rfl⟩
      exact ⟨_,Submodule.subset_span ⟨w,rfl⟩,rfl⟩)

/-- A square on the analytic stalk supplies the algebraic square used in
the determinant calculation. No extra choices of algebraic contraction. -/
theorem contract (u : ModSh.Map φ E F) (v : ModSh.Map φ N G) (x : Y.ratPt)
    (θ : E.Hom N) (d : F x →ₗ[(HolSheaf Y.ratPt) x] G x)
    (hd : ∀ w, d (u x w) = v x (θ x.val.support w))
    (a : F x →ₛₗ[fibreEval x] V)
    (b : G x →ₛₗ[fibreEval x] V)
    (D : V →ₗ[ℂ] V) (he : ∀ s, D (a s) = b (d s)) (w : E x.val.support) :
    D (read u x a w) = read v x b (θ x.val.support w) := by
  change D (a (u x w)) = b (v x (θ x.val.support w))
  rw [he,hd]
end BlockRead
#print axioms on_block_arrow
#print axioms BlockRead.read_span
#print axioms BlockRead.contract
end Positive.Active.Deng
end
