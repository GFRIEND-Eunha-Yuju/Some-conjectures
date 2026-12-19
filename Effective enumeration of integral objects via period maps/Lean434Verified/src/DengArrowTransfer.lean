import DengBlockRead

/-! # The identified analytic block at the actual order of iteration

The last index is not generally the bottom index. We select the analytic
source and its outgoing holomorphic map at this index, allowing a zero
map at the very bottom. No filtration, monodromy or polarity assumptions
are used in the selection. In particular the target is always the actual
tensor with the pullback of the differential module.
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
namespace Positive.Active.Deng.BlockRead
open Higgs
variable {Y : SchFT ℂ} {M : ModSh.{0,0,0} Y.X.𝒪} {l : ℕ}

/-- The codomain index at the bottom repeats the source. -/
def prev : Fin (l+2) → Fin (l+2) := Fin.cases 0 Fin.castSucc

theorem prev_val (j : Fin (l+2)) : (prev j).val = j.val - 1 := by
  induction j using Fin.cases with
  | zero => rfl
  | succ i => rfl

abbrev AnalyticMaps (B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)) (M : ModSh.{0,0,0} Y.X.𝒪) :=
  ∀ i : Fin (l+1), (B i.succ).Hom ((B i.castSucc).tensor (((Y.π.anHolMap cxPt)).pullMod M))

variable (B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)) (d : AnalyticMaps B M)

def outgoing (j : Fin (l+2)) : (B j).Hom ((B (prev j)).tensor (((Y.π.anHolMap cxPt)).pullMod M)) :=
  Fin.cases (motive := fun i => (B i).Hom ((B (prev i)).tensor (((Y.π.anHolMap cxPt)).pullMod M))) 0 d j

/-- The square is at stalks, before taking a fibre. Both vertical arrows
are the comparisons to the specified blocks, not arbitrary maps to a
fixed vector space. -/
structure Matched (k : ℕ) {E N : ModSh.{0,0,0} Y.X.𝒪} (θ : E.Hom (N.tensor M)) where
  index : Fin (l+2)
  order : index.val + k = l+1
  u : ModSh.Map (Y.π.anHolMap cxPt) E (B index)
  v : ModSh.Map (Y.π.anHolMap cxPt) N (B (prev index))
  source : u.IsBC
  target : v.IsBC
  comm : ∀ (x : Y.ratPt) (w : E x.val.support),
    outgoing B d index x (u x w) = (v.tensor (((Y.π.anHolMap cxPt)).unitMod M)) x (θ x.val.support w)

section Transfer
variable [IsIntegral Y.X] (Q : Fin (l+2) → ModSh.{0,0,0} Y.X.𝒪) (hQ : ∀ j, (Q j).VB)
  (θ : ∀ i : Fin (l+1), (Q i.succ).Hom ((Q i.castSucc).tensor M))
  (u : ∀ i, ModSh.Map (Y.π.anHolMap cxPt) (Q i) (B i)) (bc : ∀ i, (u i).IsBC)
  (square : ∀ i : Fin (l+1), (bc i.succ).baseChange
    ((u i.castSucc).tensor (((Y.π.anHolMap cxPt)).unitMod M)) (θ i) = d i)
local notation "C₁" => Chain.ofGrading (gradingOfBlocks Q hQ θ)

include bc square in
theorem matched_at (k : ℕ) (hk : k ≤ (C₁).p₀) :
    Nonempty (Matched B d k ((C₁).θ k)) := by
  apply on_block_arrow Q hQ θ k hk (fun _ _ f => Nonempty (Matched B d k f))
  · intro h
    refine ⟨⟨0,by change 0 + k = _; omega,u 0,u 0,bc 0,bc 0,?_⟩⟩
    intro x w
    change (0 : (B 0) x →ₗ[((HolSheaf Y.ratPt)) x] _) _ = ((u 0).tensor (((Y.π.anHolMap cxPt)).unitMod M)) x 0
    rw [map_zero]; rfl
  · intro i hi
    refine ⟨⟨i.succ,by rw [Fin.val_succ]; omega,u i.succ,u i.castSucc,bc i.succ,bc i.castSucc,?_⟩⟩
    intro x w
    change d i x (u i.succ x w) = _
    rw [← square i]
    exact (bc i.succ).baseChange_apply _ _ _ _

include bc square in
def lastMatch {L : Y.X.Line} (f : L.toMod.Hom (Q (Fin.last (l+1)))) (hf : f ≠ 0) :
    Matched B d ((C₁).lastOrder f hf) ((C₁).θ ((C₁).lastOrder f hf)) :=
  Classical.choice (matched_at B d Q hQ θ u bc square _ ((C₁).lastOrder_last f hf).1)
end Transfer

section Kernel
variable {B d} {k : ℕ} {E N : ModSh.{0,0,0} Y.X.𝒪} {θ : E.Hom (N.tensor M)}
    (W : Matched B d k θ)

/-- A kernel subsheaf evaluated in this block still lies in the
holomorphic kernel. This also applies at points where its rank jumps. -/
theorem Matched.local_le_ker (x : Y.ratPt) {S : E.Sub} (hs : S ≤ θ.ker) :
    localImage W.u x S ≤ LinearMap.ker (outgoing B d W.index x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  apply LinearMap.mem_ker.mpr
  have h : θ x.val.support w.val = 0 := hs x.val.support w.property
  rw [W.comm, h, map_zero]
end Kernel

#print axioms matched_at
#print axioms lastMatch
#print axioms Matched.local_le_ker
end Positive.Active.Deng.BlockRead
end
