import DengVBWindow

/-! # Algebraization across large jumps using the analytic Higgs differential

A map to the next lower block tensored with logarithmic forms can transmit
algebraizability in *either* direction.  Downward we contract against the
analytic pullback of the algebraic logarithmic tangent bundle; upward we use
an injective residue minor.  The tests refer only to the original analytic
arrows, before any of the blocks, other than the top line, have models.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct
open Deng.BlockRead

namespace VBHigher
variable {Y : SchFT ℂ} {m : ℕ} {D : Set Y.X}
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt
variable {K : ModSh.{0,0,0} Y.X.𝒪} {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- Dualize each local frame; the rank can vary between components. -/
theorem dual_vb (hK : K.VB) : (hK.fp.ihom Y.X.𝒪.self).VB := by
  classical
  intro x
  obtain ⟨ι,hι,h⟩ := hK x
  let := Fintype.ofFinite ι
  obtain ⟨g,hg,hb⟩ := ModSh.freeAt_iff.mp h
  obtain ⟨t,ht,hi⟩ := hg.exists_inverse hb
  refine ⟨ι,hι,ModSh.freeAt_iff_basis.mpr ⟨fun i y ↦ (Finsupp.lapply i).comp (t y),?_,?_⟩⟩
  · intro i
    exact hK.fp.regAt_ihom.mpr
      (((ModSh.homRegOn_lapply (R := Y.X.𝒪) i).homRegAt Filter.univ_mem).comp ht)
  · filter_upwards [hi] with y hy
    let b := Module.Basis.ofRepr
      (LinearEquiv.ofLinearMap (t y) (g y) (LinearMap.ext hy.1) (LinearMap.ext hy.2))
    refine ⟨b.dualBasis,fun i ↦ LinearMap.ext fun v ↦ ?_⟩
    exact b.dualBasis_apply i v

/-- No algebraization of the unknown graded pieces is involved in this pairing. -/
def evaluation (hK : K.VB) :
    (((φ).pullMod K).tensor ((φ).pullMod (hK.fp.ihom Y.X.𝒪.self))).Hom (𝓐).self :=
  (tensor_bc hK (dual_vb hK) ((φ).isBC_unitMod K) ((φ).isBC_unitMod _)).baseChange
    (φ).toMod (hK.fp.eval Y.X.𝒪.self).flip.lift

/-- Contract the given analytic arrow with log tangent vectors, not with
chosen global vector fields. -/
def contract (hK : K.VB) (a : F.Hom (G.tensor ((φ).pullMod K))) :
    (F.tensor ((φ).pullMod (hK.fp.ihom Y.X.𝒪.self))).Hom G :=
  ((G.tensorRid.toHom.comp ((ModSh.Hom.id G).tensor (evaluation hK))).comp
    (G.tensorAssoc ((φ).pullMod K) ((φ).pullMod (hK.fp.ihom Y.X.𝒪.self))).toHom).comp
      (a.tensor (.id ((φ).pullMod (hK.fp.ihom Y.X.𝒪.self))))

/-- The residue-fibre epimorphism test, without choosing trivializations. -/
def FibreOnto (b : F.Hom G) (x : Y.ratPt) : Prop :=
  ⊤ ≤ LinearMap.range (b x) ⊔ IsLocalRing.maximalIdeal (𝓐 x) • (⊤ : Submodule (𝓐 x) (G x))

theorem FibreOnto.surjective {b : F.Hom G} {x : Y.ratPt} (h : FibreOnto b x)
    (hg : G.FTAt x) : Surjective (b x) := by
  apply LinearMap.range_eq_top.mp
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot hg.finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (𝓐 x)) bot_ne_top).ge h)

section Comparison
variable [IsProjective Y.π] [Smooth Y.π]

/-- Only the *other* end of an edge has to have been reached so far. -/
theorem span_tensor (hF : F.VB) (h : ∀ x, lineSpan F x = ⊤) (hK : K.VB) :
    ∀ x, lineSpan (F.tensor ((φ).pullMod K)) x = ⊤ := by
  obtain ⟨P⟩ := (presentation_iff_lineSpan hF).mpr h
  let A := P.realize hF
  exact analytic_span (A.vb.tensor hK).fp (tensor_bc A.vb hK A.bc ((φ).isBC_unitMod K))

/-- A fibrewise injective Higgs arrow gives generation of its source from
its target block. The cokernel need not be given a presentation. -/
theorem up (hK : K.VB) (a : F.Hom (G.tensor ((φ).pullMod K)))
    (hf : F.VB) (hg : G.VB) (ha : ∀ x, FibreMinor a x) (h : ∀ x, lineSpan G x = ⊤) :
    ∀ x, lineSpan F x = ⊤ := by
  have ht := hg.tensor (((φ).isBC_unitMod K).vb hK)
  have hs := fun x ↦ (ha x).spec (hf.ft x) (ht.fp x)
  exact span_subbundle a (fun x ↦ (hs x).1) (fun x ↦ (hs x).2.1) (span_tensor hg h hK)

/-- Even the lowest block may have arbitrary rank. No global sections of it
are specified: the residue test uses only the coefficients of the arrow. -/
theorem down (hK : K.VB) (a : F.Hom (G.tensor ((φ).pullMod K)))
    (hf : F.VB) (hg : G.VB) (ha : ∀ x, FibreOnto (contract hK a) x)
    (h : ∀ x, lineSpan F x = ⊤) : ∀ x, lineSpan G x = ⊤ :=
  lineSpan_quotient (contract hK a) (fun x ↦ (ha x).surjective (hg.ft x))
    (span_tensor hf h (dual_vb hK))
end Comparison

/-- Every nonempty interval of large jumps has an arrow entering it from
one side. The two directions refer to propagation of generation, not the
orientation of the Higgs differential. -/
def Cuts (big fromAbove fromBelow : Fin (m+1) → Prop) : Prop :=
  ∀ a b : Fin (m+1), a ≤ b → (∀ i, a ≤ i → i ≤ b → big i) →
    fromAbove b ∨ ∃ k : Fin (m+1), k.succ = a.castSucc ∧ fromBelow k

/-- If any block fails, start at the first failure. All subsequent blocks
must fail, contrary to the last block being a line. -/
theorem propagate {big fromAbove fromBelow : Fin (m+1) → Prop}
    (hc : Cuts big fromAbove fromBelow) (P : Fin (m+2) → Prop)
    (last : P (Fin.last (m+1))) (small : ∀ i : Fin (m+1), ¬big i → P i.castSucc)
    (downward : ∀ i : Fin (m+1), fromAbove i → P i.succ → P i.castSucc)
    (upward : ∀ i : Fin (m+1), fromBelow i → P i.castSucc → P i.succ) :
    ∀ i : Fin (m+1), P i.castSucc := by
  classical
  intro z
  by_contra hz
  let bad := {i : Fin (m+1) | ¬P i.castSucc}
  obtain ⟨a,ha,hmin⟩ := wellFounded_lt.has_min bad ⟨z,hz⟩
  have hleft (k : Fin (m+1)) (e : k.succ = a.castSucc) : P k.castSucc := by
    by_contra hk
    have eq : k.val + 1 = a.val := congrArg Fin.val e
    exact hmin k hk (by omega)
  have step (b : Fin (m+1)) (hab : a ≤ b) : ¬P b.succ := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      have run (i : Fin (m+1)) (lo : a ≤ i) (hi : i ≤ b) : ¬P i.castSucc := by
        by_cases e : a = i
        · subst i; exact ha
        let k : Fin (m+1) := ⟨i.val-1,by omega⟩
        have ek : k.succ = i.castSucc := by apply Fin.ext; simp only [k,Fin.val_succ,Fin.val_castSucc]; omega
        rw [← ek]
        have eq : k.val + 1 = i.val := congrArg Fin.val ek
        exact ih k (by omega) (by omega)
      have large (i : Fin (m+1)) (lo : a ≤ i) (hi : i ≤ b) : big i :=
        of_not_not fun h ↦ run i lo hi (small i h)
      intro hp
      rcases hc a b hab large with h | ⟨k,e,h⟩
      · exact run b hab le_rfl (downward b h hp)
      · exact ha (e ▸ upward k h (hleft k e))
  exact step (Fin.last m) (Fin.le_last _) last

section Flag
variable (T : AnalyticFlag Y m)

theorem all_vb (i : Fin (m+2)) : (T.block i).VB := by
  cases i using Fin.lastCases with
  | last => rw [T.block_last]; exact T.step_vb _
  | cast i => exact T.block_vb i

/-- Full row rank after contracting with tangent vectors. -/
def Incoming (hd : SNC Y.π D) (θ : T.Arrows D) (i : Fin (m+1)) : Prop :=
  ∀ x, FibreOnto (contract (logCotangent_vb hd) (θ i).glue) x

/-- Full column rank before contraction. -/
def Outgoing (θ : T.Arrows D) (i : Fin (m+1)) : Prop :=
  ∀ x, FibreMinor (θ i).glue x

variable [IsProjective Y.π] [Smooth Y.π] [PreconnectedSpace Y.ratPt]

theorem ambient_of_cuts (hd : SNC Y.π D) (θ : T.Arrows D)
    (ρ : Fin (m+1) → Y.ratPt → ℕ)
    (hf : ∀ i x, (T.block i.castSucc).FreeAt x (Fin (ρ i x)))
    (hc : Cuts (fun i ↦ ∀ x, 1 < ρ i x) (Incoming T hd θ) (Outgoing T θ)) : T.Ambient := by
  refine (VBWindow.ambient_iff T).mpr (propagate hc (fun i ↦ ∀ x, lineSpan (T.block i) x = ⊤)
    ?_ ?_ ?_ ?_)
  · let A := (holLine T.top).transport T.identify
    rw [T.block_last]
    exact analytic_span A.vb.fp A.bc
  · intro i hi
    obtain ⟨x,hx⟩ := not_forall.mp hi
    obtain ⟨A⟩ := (Built.of_small (hf i) ⟨x,not_lt.mp hx⟩).model
    exact analytic_span A.vb.fp A.bc
  · intro i hi
    exact down (logCotangent_vb hd) (θ i).glue (all_vb T _) (T.block_vb i) hi
  · intro i hi
    exact up (logCotangent_vb hd) (θ i).glue (all_vb T _) (T.block_vb i) hi
end Flag
end VBHigher

attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
set_option maxRecDepth 4096
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht
local notation "θ₀" => VBWindow.Square.active (X.windowVBSquare h j hb ht)
local notation "ρ₀" => X.weightJump h j
local notation "in₀" => VBHigher.Incoming (T₀) X.T.B.active_snc (θ₀)
local notation "out₀" => VBHigher.Outgoing (T₀) (θ₀)
set_option backward.isDefEq.respectTransparency true

/-- Test only intervals on which all the actual rank jumps exceed one.
Both tests are on the automatic *active* differential, including the
projection at the top. No analytic arrow is an additional input. -/
theorem largeJumps_of_higgs_cuts
    (hc : VBHigher.Cuts (fun i ↦ ∀ x, 1 < ρ₀ i x) (in₀) (out₀)) : X.LargeJumps h j := by
  have := ret_ratPt_connected (Z₁)
  apply (X.weight_ambient_iff_large h j hb ht).mp
  refine VBHigher.ambient_of_cuts (T₀) X.T.B.active_snc (θ₀) (ρ₀) ?_ hc
  intro i x
  have e : (T₀).block i.castSucc = subquotient (X.weight_le h j i) :=
    (X.weightData h j hb ht).block i
  rw [e]
  exact (X.weight_minor_free h j hb i x).2

/-- The downward-only criterion needs no small jump even at the bottom. -/
theorem largeJumps_of_contractions
    (hd : ∀ i : Fin (l+1), (∀ x, 1 < ρ₀ i x) → in₀ i) : X.LargeJumps h j :=
  X.largeJumps_of_higgs_cuts h j hb ht fun _ b hab hbig ↦ .inl (hd b (hbig b hab le_rfl))

/-- In the opposite direction the lowest block need only be small at one
centre. No condition is imposed on the arrow out of the top line. -/
theorem largeJumps_of_minors (h0 : ∃ x, ρ₀ 0 x ≤ 1)
    (hu : ∀ i : Fin l, (∀ x, 1 < ρ₀ i.succ x) → out₀ i.castSucc) : X.LargeJumps h j := by
  apply X.largeJumps_of_higgs_cuts h j hb ht
  intro a b hab hbig
  have ha := hbig a le_rfl hab
  cases a using Fin.cases with
  | zero =>
    obtain ⟨x,hx⟩ := h0
    exact False.elim ((not_lt.mpr hx) (ha x))
  | succ i => exact .inr ⟨i.castSucc,rfl,hu i ha⟩

#print axioms VBHigher.dual_vb
#print axioms VBHigher.evaluation
#print axioms VBHigher.contract
#print axioms VBHigher.FibreOnto.surjective
#print axioms VBHigher.span_tensor
#print axioms VBHigher.up
#print axioms VBHigher.down
#print axioms VBHigher.propagate
#print axioms VBHigher.all_vb
#print axioms VBHigher.ambient_of_cuts
#print axioms largeJumps_of_higgs_cuts
#print axioms largeJumps_of_contractions
#print axioms largeJumps_of_minors
end Positive.Active.SelectedFrame.SectionModel
end
