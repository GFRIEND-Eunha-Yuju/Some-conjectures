import DengInteriorArrow
import DengSatPositive
import WholeDetWindow

/-! # The marked Griffiths arrow and the terminal determinant on one sheet

The starting morphism is constructed, not part of the data of the blocks.
Its source is the pullback of the big line chosen downstairs before taking the cover.
The highest piece needs only a lower bound; the terminal metric remains a test. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 140000
universe i

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
  SheetModel.smooth SheetModel.proj
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))

open scoped TensorProduct
open Restriction Deng.TorsionDet Deng.MetricCocycle
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Λ₁" => X.T.B.μ.hom.lineMap X.D
local notation "Ω₀" => Off (X.T.B.μ.hom ⁻¹' X.W.edge)

/-- The base section does not just survive in the generic fibre. The
selected map to the actual summand is a stalk isomorphism at every
complex point over the open patch. -/
theorem interior_top {U : ModSh.{0,0,0} X.T.B.Z.X.𝒪} (hu : UpperPower h X.W n X.D)
    (hb : U.VB) (hr : genericRank U = 1)
    (ht : X.r.LowerTop h X.W X.T.B n (TopIdentify.representative hb hr)) :
    ∃ j : (Λ₁).toMod.Hom U, j ≠ 0 ∧ (∀ x, Function.Injective (j x)) ∧
      ∀ p : Ω₀, Function.Bijective (j p.val.val.support) := by
  obtain ⟨i,hi,hin,hbi⟩ := X.r.interior_of_opposite_bounds h X.W X.T.B hu ht
  let e := TopIdentify.realization hb hr
  exact ⟨e.toHom.comp i,TopIdentify.transport_equiv e hi,
    fun x => (e x).injective.comp (hin x),fun p => (e _).bijective.comp (hbi p)⟩

/-- The only datum from the base metric is an upper bound for the
chosen marked degree. Neither a splitting of its pullback into the top
piece nor a map into any of the lower pieces is supplied. -/
structure MarkedGrading (n : ℕ) where
  V : ModSh.{0,0,0} X.T.B.Z.X.𝒪
  Q : Fin (l+2) → ModSh.{0,0,0} X.T.B.Z.X.𝒪
  vb : V.VB
  e : V.Equiv (ModSh.pi Q)
  θ : ∀ j : Fin (l+1), (Q j.succ).Hom
    ((Q j.castSucc).tensor (logCotangent X.T.B.Z.π X.T.B.boundary.divisor))
  rank : genericRank (Q (Fin.last (l+1))) = 1
  marked : X.r.LowerTop h X.W X.T.B n
    (TopIdentify.representative (vb_of_split vb e _) rank)

namespace MarkedGrading
variable {X h} (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "P₁" => A.Q (Fin.last (l+1))
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ

def initial : (Λ₁).toMod.Hom P₁ :=
  (X.interior_top h hu (hQ _) A.rank A.marked).choose

theorem nonzero : A.initial hu ≠ 0 :=
  (X.interior_top h hu (hQ _) A.rank A.marked).choose_spec.1

theorem injective (x : X.T.B.Z.X) : Function.Injective (A.initial hu x) :=
  (X.interior_top h hu (hQ _) A.rank A.marked).choose_spec.2.1 x

theorem bijective (p : Ω₀) : Function.Bijective (A.initial hu p.val.val.support) :=
  (X.interior_top h hu (hQ _) A.rank A.marked).choose_spec.2.2 p

local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB

theorem block_of_sat (hp : Approximable D₁⁻¹) : X.BlockDet := by
  refine ⟨A.V,A.Q,A.vb,A.e,A.θ,i₁,hi₁,?_⟩
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    hp.mul_eff (X.T.lastSatDet_div_lastDet C₁ i₁ hi₁ hL hB)

open SatPositive
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "F₁" => frames (X.T.B.Z.holLine cxPt D₁⁻¹)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {P₁' : Model V}

theorem block_of_discs {φ : X.T.B.Z.pt cxPt → ℝ} {Ω : Set (X.T.B.Z.pt cxPt)}
    {η : Form (X.T.B.Z.pt cxPt)} (hm : (F₁).Represents φ η) (hΩ : Dense Ω)
    (hd : OnDiscs P₁' θ₁ S₁ R₁ (fun x : X.T.B.Z.pt cxPt ↦ x.val) F₁ φ Ω) : X.BlockDet :=
  A.block_of_sat hu (X.T.lastSatDet_inv_of_discs C₁ i₁ hi₁ hL hB hm hΩ hd)

/-- No sign or positivity appears in this test. The metric must be
smooth on the entire projective model; the Gram comparison only needs
to hold on a dense set. The model may be that of a tensor power. -/
def DiscComparison : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
    (M : Model V) (φ : X.T.B.Z.pt cxPt → ℝ) (Ω : Set (X.T.B.Z.pt cxPt))
    (η : Form (X.T.B.Z.pt cxPt)),
    (F₁).Represents φ η ∧ Dense Ω ∧
      OnDiscs M θ₁ S₁ R₁ (fun x : X.T.B.Z.pt cxPt ↦ x.val) F₁ φ Ω

theorem block (hd : A.DiscComparison hu) : X.BlockDet := by
  obtain ⟨V,_,_,_,M,φ,Ω,η,hm,hΩ,hd⟩ := hd
  exact A.block_of_discs hu hm hΩ hd

#print axioms block
#print axioms interior_top
#print axioms nonzero
#print axioms injective
#print axioms bijective
#print axioms block_of_sat
#print axioms block_of_discs
end MarkedGrading
end Positive.Active.SelectedFrame.SectionModel
end
