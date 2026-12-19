import DengProjectedOpen
import DengWindowSaturation
import DengCollarBridge

/-! # Divisorial rank of a saturated image

At a PID stalk the saturated inclusion splits. Spread a basis of the
summand together with a basis of the complement, not just a generating
family. This controls nearby residue fibres even when the stalk itself
is not a complex point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.GramImage.OpenRank
open GramTransition TorsionDet BlockRead Higgs.Plucker

private theorem bases_of_retraction {R V : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] (P : Submodule R V) (p : V →ₗ[R] P) (hp : ∀ v : P, p v = v) :
    ∃ (s d : ℕ) (a : Basis (Fin s) R P) (b : Basis (Fin s ⊕ Fin d) R V),
      ∀ i, b (.inl i) = (a i).val := by
  let a := finBasis R P
  let c := finBasis R (LinearMap.ker p)
  let e := P.prodEquivOfIsCompl (LinearMap.ker p) (LinearMap.isCompl_of_proj hp)
  refine ⟨_, _, a, (a.prod c).map e, fun i ↦ ?_⟩
  rw [Basis.map_apply, Basis.prod_apply]
  change (a i).val + (0 : V) = (a i).val
  exact add_zero _

section Stalk
variable {X : Scheme.{0}} [IsIntegral X] {E N : ModSh.{0,0,0} X.𝒪}

/-- The size of the local frame is forced by restricting it to the
function field. No rank constancy or freeness on a prescribed open is assumed. -/
private theorem spread_adapted (j : E.Hom N) (x : X) (he : E.FPAt x) (hn : N.FPAt x)
    {s d : ℕ} (a : Basis (Fin s) (X.𝒪 x) (E x)) (b : Basis (Fin s ⊕ Fin d) (X.𝒪 x) (N x))
    (hb : ∀ i, b (.inl i) = j x (a i)) :
    ∃ v : Fin (genericRank E) → E.Raw, ∀ᶠ y in 𝓝 x, Adapted j v y := by
  choose v hv ev using fun i ↦ E.exists_regAt (a i)
  choose w hw ew using fun i : Fin d ↦ N.exists_regAt (b (.inr i))
  let t : Fin s ⊕ Fin d → N.Raw := Sum.elim (fun i ↦ j.rawMap (v i)) w
  have ht : ∀ i, N.RegAt x (t i) := by
    rintro (i|i)
    · exact j.regAt (hv i)
    · exact hw i
  have et : ∀ i, b i = t i x := by
    rintro (i|i)
    · rw [hb, ← ev]; rfl
    · exact (ew i).symm
  have ha := he.eventually_basis hv a (fun i ↦ (ev i).symm)
  have hr : genericRank E = s := by
    let : Field (X.𝒪 (genericPoint X)) := inferInstanceAs (Field X.Fn)
    obtain ⟨c, _⟩ := (genericGen x).mem_of_nhds ha
    exact (finrank_eq_card_basis c).trans (Fintype.card_fin s)
  rw [hr]
  refine ⟨v, ?_⟩
  filter_upwards [eventually_all.mpr fun i ↦ (hv i).eventually, ha,
    hn.eventually_basis ht b et] with y hy h₁ h₂
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨f,hf⟩ := h₂
  refine ⟨hy, ?_, Fin d, inferInstance, f, fun i ↦ hf (.inl i)⟩
  rw [show (fun i ↦ v i y) = ⇑c from (funext hc).symm]
  exact c.span_eq

/-- Extend the actual saturated inclusion to an ambient frame near any
PID stalk, including the generic point. The original source need not be free. -/
theorem saturated_adapted_pid [IsLocallyNoetherian X] (j : E.Hom N) (hN : N.VB)
    (x : X) [IsPrincipalIdealRing (X.Os x)] :
    ∃ v : Fin (genericRank (saturation j).mod) → (saturation j).mod.Raw,
      ∀ᶠ y in 𝓝 x, Adapted (saturation j).subtype v y := by
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  let : IsPrincipalIdealRing (X.𝒪 x) := inferInstanceAs (IsPrincipalIdealRing (X.Os x))
  let := (hN x).free
  let := (hN.ft x).finite
  have hs : (saturation j).mod.FP := fromGeneric_fp hN.fp _
  obtain ⟨p,hp⟩ := split_saturation_pid j x hN.ft
  obtain ⟨_,_,a,b,hb⟩ := bases_of_retraction ((saturation j).stalk x) p
    (fun v ↦ DFunLike.congr_fun hp v)
  exact spread_adapted (saturation j).subtype x (hs x) (hN.fp x) a b hb

/-- On a smooth integral sheet each point of coheight at most one has
one such Zariski neighbourhood, with no restriction to closed points. -/
theorem saturated_adapted_codim_one (π : X ⟶ Sp ℂ) [Smooth π] (j : E.Hom N) (hN : N.VB)
    (x : X) (hx : Order.coheight x ≤ 1) :
    ∃ v : Fin (genericRank (saturation j).mod) → (saturation j).mod.Raw,
      ∀ᶠ y in 𝓝 x, Adapted (saturation j).subtype v y := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := π.isRegularLocalRing x
  have : IsPrincipalIdealRing (X.Os x) := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 6 1).mp
    rw [Scheme.coheight_of_regular] at hx
    have h : IsLocalRing.embeddingDim (X.Os x) ≤ 1 := by exact_mod_cast hx
    exact h
  exact saturated_adapted_pid j hN x

#print axioms saturated_adapted_pid
#print axioms saturated_adapted_codim_one
end Stalk

section Projected
variable {Z : SchFT ℂ} {D : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    {E N : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

/-- Zariski closure in the whole scheme of the supports of actual rank drops
on the open sheet. The boundary is not inserted as an exceptional divisor. -/
def rankBad (S : N.Sub) (r : ℕ) : Set Z.X :=
  closure ((fun p : Off D ↦ p.val.val.support) '' {p | finrank ℂ (fibreSpan u J S p) < r})

variable [IsIntegral Z.X] [Smooth Z.π]

/-- Exact projected rank on a neighbourhood of each divisorial point.
The test is on all complex points in that neighbourhood, not only on
complex points whose own support happens to have coheight one. -/
theorem saturated_read_rank_near (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (j : E.Hom N) (hN : N.VB) (x : Z.X) (hx : Order.coheight x ≤ 1) :
    ∃ U : Set Z.X, IsOpen U ∧ x ∈ U ∧ ∀ p : Off D, p.val.val.support ∈ U →
      finrank ℂ (fibreSpan u J (saturation j) p) = genericRank (saturation j).mod := by
  obtain ⟨v,hv⟩ := saturated_adapted_codim_one Z.π j hN x hx
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp hv
  refine ⟨U,ho,hxU,fun p hp ↦ ?_⟩
  have ha : Adapted (saturation j).subtype v p.val.val.support := hU hp
  exact ha.read_rank u J hu (hJ p) (saturation j).range_subtype

/-- Even the closure of the projected rank-drop locus has codimension
at least two. There is no surjectivity requirement on `toSaturation`. -/
theorem saturated_rankBad_codim (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (j : E.Hom N) (hN : N.VB) {r : ℕ} (hr : genericRank (saturation j).mod = r)
    (x : Z.X) (hx : x ∈ rankBad u J (saturation j) r) : 1 < Order.coheight x := by
  subst r
  by_contra! h
  obtain ⟨U,ho,hxU,he⟩ := saturated_read_rank_near u J hu hJ j hN x h
  obtain ⟨_,hy,p,hp,rfl⟩ := mem_closure_iff_nhds.mp hx U (ho.mem_nhds hxU)
  exact (ne_of_lt hp) (he p hy)

#print axioms saturated_read_rank_near
#print axioms saturated_rankBad_codim
end Projected
end Positive.Active.Deng.SatSingular.GramImage.OpenRank

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.SatSingular Deng.BlockRead
  Deng.SatSingular.GramImage Deng.SatSingular.GramImage.OpenRank
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
attribute [local irreducible] generalChart generalSystem
set_option backward.isDefEq.respectTransparency true
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "last₀" => Fin.last (l+1)

namespace MarkedGrading
variable {X h} {n : ℕ} (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁
local notation "S₁" => saturation (e₁)
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)
local notation "W₁" => A.windowMatch hu j hb ht ha c
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)

/-- The bad locus for the actual terminal saturation in the graded piece.
Only the window detection test above the top is needed at the last index.
No claim is made about the unsaturated contraction. -/
theorem window_rankBad_codim
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (x : (Z₁).X) (hx : x ∈ rankBad (W₁).u (J₁) S₁ R₁) : 1 < Order.coheight x := by
  have hr : genericRank (S₁).mod = R₁ := saturation_rank (e₁)
    (((θ₁).ker.subtype_injective _).comp (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _))
  exact saturated_rankBad_codim (W₁).u (J₁) (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) (e₁) (hN) hr x hx

#print axioms window_rankBad_codim
end MarkedGrading
end Positive.Active.SelectedFrame.SectionModel
end
