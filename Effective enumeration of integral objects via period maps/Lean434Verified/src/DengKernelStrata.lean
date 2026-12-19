import DengStratumHigher

/-!
# Terminal kernels and positive-dimensional rank strata

The two ambient sheaves matter. Full generic rank in the kernel eliminates
its Plücker base locus, but need not split the kernel in the graded piece.
For the latter we test the image of the last Higgs map at *nonclosed*
interior points. A split inclusion there excludes even the Zariski closure
of the complex rank-drop locus. No flatness is required at closed points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular.GramImage.OpenRank
open GramTransition TorsionDet BlockRead Higgs.Plucker
open private spread_adapted from DengRankBad
open private split_of_projective from DengCollarBridge
open private gen_hom from DengDetExtension

section Algebra
variable {R V : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

private theorem free_retract (P : Submodule R V) (p : V →ₗ[R] P)
    (hp : p.comp P.subtype = LinearMap.id) : Module.Finite R P ∧ Module.Free R P := by
  have := Module.Finite.of_surjective p (fun v ↦ ⟨v.val, DFunLike.congr_fun hp v⟩)
  have := Module.Projective.of_split P.subtype p hp
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

private theorem split_bases (P : Submodule R V) (p : V →ₗ[R] P)
    (hp : p.comp P.subtype = LinearMap.id) :
    ∃ (s d : ℕ) (a : Basis (Fin s) R P) (b : Basis (Fin s ⊕ Fin d) R V),
      ∀ i, b (.inl i) = (a i).val := by
  have hc : IsCompl P (LinearMap.ker p) := LinearMap.isCompl_of_proj
    (fun v : P ↦ DFunLike.congr_fun hp v)
  obtain ⟨_, _⟩ := free_retract P p hp
  obtain ⟨_, _⟩ := free_retract _ _ (Submodule.projectionOnto_comp_subtype hc.symm)
  let a := finBasis R P
  let b := finBasis R (LinearMap.ker p)
  refine ⟨_, _, a, (a.prod b).map (P.prodEquivOfIsCompl _ hc), fun i ↦ ?_⟩
  rw [Basis.map_apply, Basis.prod_apply]
  change (a i).val + (0 : V) = (a i).val
  exact add_zero _
end Algebra

section Kernel
variable {X : Scheme.{0}} [IsIntegral X] {E N M : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

/-- Full rank *in the kernel* identifies the saturation in the graded piece
with the actual kernel. The reverse inclusion only needs generization. -/
theorem saturation_eq_kernel (θ : N.Hom M) (i : E.Hom θ.ker.mod) (hN : N.VB)
    (hs : saturation (θ.ker.subtype.comp i) ≤ θ.ker) (hi : Injective (i η))
    (hr : genericRank θ.ker.mod ≤ genericRank E) :
    saturation (θ.ker.subtype.comp i) = θ.ker := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hN.ft η).finite
  have he : LinearMap.range (i η) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, LinearMap.finrank_range_of_inj hi]
    exact hr
  refine le_antisymm hs (ModSh.Sub.le_def.mpr fun x v hv ↦ ?_)
  obtain ⟨z,hz⟩ := LinearMap.range_eq_top.mp he ((genericGen x).actMod θ.ker.mod ⟨v,hv⟩)
  exact ⟨z,(congrArg (θ.ker.subtype η) hz).trans (gen_hom θ.ker.subtype x ⟨v,hv⟩).symm⟩

/-- A minimal generating family stays spanning on passage to the generic
point. If it has at most the generic rank many elements, independence over
the function field descends to independence over the local domain. -/
theorem free_of_spanFinrank_le (hE : E.FT) (x : X)
    (h : (⊤ : Submodule (X.𝒪 x) (E x)).spanFinrank ≤ genericRank E) :
    Module.Free (X.𝒪 x) (E x) := by
  classical
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE x).finite
  obtain ⟨t,ht,hsp⟩ := (Module.Finite.fg_top (R := X.𝒪 x) (M := E x)).exists_span_finset_card_eq_spanFinrank
  choose v hv ev using fun i : ↥t ↦ E.exists_regAt i.val
  have hspan : Submodule.span (X.𝒪 x) (Set.range fun i ↦ v i x) = ⊤ := by
    have he : (Set.range fun i : ↥t ↦ v i x) = (t : Set (E x)) := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        change v i x ∈ t
        rw [ev]
        exact i.property
      · exact fun hz ↦ ⟨⟨z,hz⟩,ev _⟩
    rwa [he]
  have hg := (genericGen x).mem_of_nhds ((hE x).eventually_span hv hspan)
  have hl : LinearIndependent (X.𝒪 η) (fun i ↦ v i η) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hg.ge (by rw [Fintype.card_coe,ht]; exact h)
  refine Module.Free.of_basis (Basis.mk ?_ hspan.ge)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg ((genericGen x).actMod E) hc
  simp only [map_sum, map_smulₛₗ, map_zero, (genericGen x).actMod_regAt (hv _)] at he
  exact (map_eq_zero_iff _ (genericGen x).actRing_𝒪_injective).mp
    (Fintype.linearIndependent_iff.mp hl (fun j ↦ (genericGen x).actRing X.𝒪 (c j)) he i)

/-- A purely numerical test on the image of a morphism. This counts
minimal generators as a module, not dimensions of images on residue fibres. -/
theorem free_image_of_spanFinrank_le (θ : N.Hom M) (hN : N.FT) (x : X)
    (h : (LinearMap.range (θ x)).spanFinrank ≤ genericRank θ.range.mod) :
    Module.Free (X.𝒪 x) (LinearMap.range (θ x)) := by
  have hft : θ.range.mod.FT := hN.of_surjective
    (θ.codRestrict θ.range fun _ v ↦ ⟨v,rfl⟩) (fun y ↦ (θ y).surjective_rangeRestrict)
  exact free_of_spanFinrank_le hft x ((Submodule.spanFinrank_top (θ x).range).le.trans h)

end Kernel

section Readout
variable {Z : SchFT ℂ} {D : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
  {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  {E N M : ModSh.{0,0,0} Z.X.𝒪} (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
  [IsIntegral Z.X]

/-- Splitting at a scheme point, without any codimension restriction, is
sufficient to exclude the closure of the drops seen by the complex readout. -/
theorem notMem_rankBad_of_split (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (S : N.Sub) (hS : S.mod.FP) (hN : N.VB) {r : ℕ} (hr : genericRank S.mod = r)
    (x : Z.X) (p : N x →ₗ[Z.X.𝒪 x] S.mod x) (hp : p.comp (S.subtype x) = LinearMap.id) :
    x ∉ rankBad u J S r := by
  subst r
  let : IsLocalRing (Z.X.𝒪 x) := inferInstanceAs (IsLocalRing (Z.X.Os x))
  let := (hN x).free
  let := (hN.ft x).finite
  obtain ⟨_,_,a,b,hb⟩ := split_bases (S.stalk x) p hp
  obtain ⟨v,hv⟩ := spread_adapted S.subtype x (hS x) (hN.fp x) a b hb
  intro hx
  obtain ⟨_,hy,q,hq,rfl⟩ := mem_closure_iff_nhds.mp hx _ hv
  have ha : Adapted S.subtype v q.val.val.support := hy
  exact (ne_of_lt hq) (ha.read_rank u J hu (hJ q) S.range_subtype)

/-- This version does not require that the contraction fill the kernel. -/
theorem notMem_rankBad_of_flat_quotient (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (S : N.Sub) (hS : S.mod.FP) (hN : N.VB) {r : ℕ} (hr : genericRank S.mod = r)
    (x : Z.X) (hf : Module.Flat (Z.X.𝒪 x) (S.quotient x)) : x ∉ rankBad u J S r := by
  let : IsLocalRing (Z.X.𝒪 x) := inferInstanceAs (IsLocalRing (Z.X.Os x))
  let := (hN.ft x).finite
  have := Module.Finite.of_surjective (S.mkQ x) (S.mkQ_surjective x)
  have : Module.Free (Z.X.𝒪 x) (S.quotient x) := Module.free_of_flat_of_isLocalRing
  obtain ⟨p,hp⟩ := split_of_projective S x
  exact notMem_rankBad_of_split u J hu hJ S hS hN hr x p hp

/-- Flatness is tested on the actual image module, not on the cokernel
and not on the inclusion of this image into its target. -/
theorem notMem_rankBad_of_flat_image (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (θ : N.Hom M) (hK : θ.ker.mod.FP) (hN : N.VB) {r : ℕ} (hr : genericRank θ.ker.mod = r)
    (x : Z.X) (hf : Module.Flat (Z.X.𝒪 x) (LinearMap.range (θ x))) :
    x ∉ rankBad u J θ.ker r := by
  let : IsLocalRing (Z.X.𝒪 x) := inferInstanceAs (IsLocalRing (Z.X.Os x))
  let := (hN.ft x).finite
  have := Module.Finite.of_surjective (θ x).rangeRestrict (θ x).surjective_rangeRestrict
  have : Module.Free (Z.X.𝒪 x) (LinearMap.range (θ x)) := Module.free_of_flat_of_isLocalRing
  have : Module.Projective (Z.X.𝒪 x) (θ.ker.quotient x) :=
    Module.Projective.of_equiv (θ x).quotKerEquivRange.symm
  obtain ⟨p,hp⟩ := split_of_projective θ.ker x
  exact notMem_rankBad_of_split u J hu hJ _ hK hN hr x p hp

/-- In the full ambient rank case there is no exceptional set at all,
even if the original image was not saturated. -/
theorem rankBad_eq_empty_of_full [Smooth Z.π] (hu : u.IsBC) (hJ : ∀ p : Off D, Detects (J p))
    (i : E.Hom N) (hN : N.VB) {r : ℕ} (hr : genericRank (saturation i).mod = r)
    (he : genericRank N = r) : rankBad u J (saturation i) r = ∅ := by
  let : Field (Z.X.𝒪 (genericPoint Z.X)) := inferInstanceAs (Field Z.X.Fn)
  have hS := saturation_fp Z.π hN.fp i
  let := (hN.ft (genericPoint Z.X)).finite
  let := (hS.ft (genericPoint Z.X)).finite
  have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank (Z.X.𝒪 (genericPoint Z.X)) ((saturation i).mod (genericPoint Z.X)) =
      finrank (Z.X.𝒪 (genericPoint Z.X)) (N (genericPoint Z.X)) from hr.trans he.symm)).mp
      ((saturation i).subtype_injective _)
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ↦ ?_
  have ht (w : N x) : w ∈ (saturation i).stalk x := by
    obtain ⟨z,hz⟩ := ho ((genericGen x).actMod N w)
    obtain ⟨v,rfl⟩ := toSaturation_generic_surjective i z
    exact ⟨v,hz⟩
  exact notMem_rankBad_of_split u J hu hJ _ hS hN hr x (LinearMap.id.codRestrict _ ht) rfl

end Readout
end Positive.Active.Deng.SatSingular.GramImage.OpenRank

namespace Positive.Active.Deng.SatSingular
open TorsionDet Higgs.Plucker Kahler
open private integral_stratum from DengSatCollars
open private stratum_range from DengStratumWindow
open private split_of_projective from DengCollarBridge

section ClosedBranches
variable {Z : SchFT ℂ} {ι : Type} {I : ι → Z.X.IdealSheafData} {D : Set Z.X}
  {F : ModSh.{0,0,0} Z.X.𝒪} {A : Z.X.Line}

/-- Only at closed points, up to finitely many exceptions. At a crossing
one may choose any one incident label, independently at each point. -/
def ClosedBranchPowers (I : ι → Z.X.IdealSheafData) (D : Set Z.X)
    (F : ModSh.{0,0,0} Z.X.𝒪) : Prop :=
  ∃ E : Set Z.X, E.Finite ∧ ∀ x ∈ D, x ∈ closedPoints Z.X → x ∉ E →
    ∃ (a : ι) (y : (I a).subscheme), (I a).subschemeι y = x ∧ BranchPowers F (I a).subschemeι y

/-- Discard the labels which fail to contain the stratum *before* choosing
its closed point. The chosen label then contains the entire stratum, so
nonvanishing at that one point survives restriction to the reduced stratum. -/
theorem ClosedBranchPowers.strata [Finite ι] (hp : ClosedBranchPowers I D F)
    (u : F.Hom A.toMod) (hn : ∀ x ∈ D, (closure {x}).Infinite → x ∉ baseLocus u)
    (K : Set Z.X) (hk : IsClosed K) (hi : IsIrreducible K) (hs : K ⊆ D) (hinf : K.Infinite) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  obtain ⟨E,hE,hp⟩ := hp
  let J : Set ι := {a | ¬ K ⊆ (I a).support}
  let B := baseLocus u ∪ ⋃ a ∈ J, ((I a).support : Set Z.X)
  have hc : IsClosed B := (baseLocus_closed u).union
    (J.toFinite.isClosed_biUnion fun a _ ↦ (I a).support.isClosed)
  have hg := hi.isGenericPoint_genericPoint hk
  have ho : ¬ K ⊆ B := by
    intro h
    rcases h hg.mem with hbad | hbad
    · exact hn _ (hs hg.mem) (hg.def.symm ▸ hinf) hbad
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp hbad
    exact ha ((hg.mem_closed_set_iff (I a).support.isClosed).mp ha')
  have hmany := infinite_closedPoints_off (Z := Z) hk hi hc ho hinf
  obtain ⟨x,⟨⟨hx,hxb⟩,hxc⟩,hxe⟩ := Set.not_subset.mp (fun h ↦ hmany (hE.subset h))
  obtain ⟨a,y,hy,hy'⟩ := hp x (hs hx) hxc hxe
  have hsub : K ⊆ Set.range (I a).subschemeι := by
    have hm : x ∈ Set.range (I a).subschemeι := ⟨y,hy⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at hm ⊢
    exact of_not_not fun h ↦ hxb (.inr (Set.mem_iUnion₂.mpr ⟨a,h,hm⟩))
  have hd : BranchDirection u (I a).subschemeι y :=
    hy'.direction (by rw [hy]; exact fun h ↦ hxb (.inl h))
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := integral_stratum hi
  let i := (boundaryIdeal K).subschemeι
  have := QuasiCompact.compactSpace_of_compactSpace i
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have hr : Set.range i = K := stratum_range hk
  obtain ⟨g,he⟩ := IsClosedImmersion.exists_lift_of_reduced i (I a).subschemeι (hr.le.trans hsub)
  obtain ⟨z,hz⟩ := hr.ge hx
  have hz' : g z = y := (I a).subschemeι.isClosedEmbedding.injective
    (show (g ≫ (I a).subschemeι) z = (I a).subschemeι y by rw [he,hz,hy])
  change Approximable (i.lineMap A)
  rw [← he]
  exact hd.approximable g ⟨z,hz'⟩
end ClosedBranches

/-- Splitting inside the kernel is a separate local test: the kernel need
not itself be a vector bundle. Keep the actual minor and its named target. -/
theorem saturationMinor_notMem_of_flat {X : Scheme.{0}} [IsIntegral X]
    {M K : ModSh.{0,0,0} X.𝒪} {r : ℕ} (π : X ⟶ Sp ℂ) [Smooth π] (i : M.Hom K)
    (hK : K.FP) (S : K.Sub) (hs : S = saturation i) (hS : S.mod.FT)
    (hr : genericRank S.mod = r) (F : ModSh.{0,0,0} X.𝒪) (L : X.Line)
    (hf : F = kernelForms π hK r) (hl : L = detLine π hS hr) (x : X)
    (hflat : Module.Flat (X.𝒪 x) (S.quotient x)) :
    x ∉ baseLocus (saturationMinor π i hK S hs hS hr F L hf hl).hom := by
  subst S F L
  let : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  let := (hK.ft x).finite
  have := Module.Finite.of_surjective ((saturation i).mkQ x) ((saturation i).mkQ_surjective x)
  have : Module.Free (X.𝒪 x) ((saturation i).quotient x) := Module.free_of_flat_of_isLocalRing
  obtain ⟨p,hp⟩ := split_of_projective (saturation i) x
  exact outside_of_split π i hK hS hr x p hp

end Positive.Active.Deng.SatSingular

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

open Deng.KernelSym Deng.SatPositive Kahler
local notation "W₁" => A.windowMatch hu j hb ht ha c
open Deng.SatSingular.GramImage.OpenRank
attribute [local irreducible] generalChart generalSystem
local notation "last₀" => Fin.last (l+1)
local notation "upper₀" => j + (Fin.val (last₀) : ℤ) + 1
set_option maxHeartbeats 4500000

local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)
local notation "bad₁" => rankBad (BlockRead.Matched.u W₁) (J₁) S₁ R₁
local notation "L₁" => (D₁)⁻¹
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "B₀" => X.T.B.boundary.J

/-- This equality is inside the graded piece, not just an equality of
ranks or a comparison of determinant lines. -/
theorem last_ambient_saturation_eq_kernel (hr : genericRank (θ₁).ker.mod ≤ R₁) :
    S₁ = (θ₁).ker :=
  saturation_eq_kernel θ₁ j₁ hN (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _) hr

private theorem ambient_rank : genericRank (S₁).mod = R₁ :=
  saturation_rank (e₁) (((θ₁).ker.subtype_injective _).comp
    (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _))

/-- No hypothesis on the generic size of the kernel. In particular this
can be used when the contraction has strictly smaller rank. -/
theorem window_rankBad_notMem_of_flat_quotient
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (x : (Z₁).X) (hf : Module.Flat ((Z₁).X.𝒪 x) ((S₁).quotient x)) : x ∉ bad₁ :=
  notMem_rankBad_of_flat_quotient (W₁).u (J₁) (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) S₁
    (saturation_fp (Z₁).π (hN).fp (e₁)) hN (A.ambient_rank hu) x hf

/-- A numerical condition on the actual final Higgs image, without a
constant-rank hypothesis on any surrounding open of complex points. -/
theorem window_rankBad_notMem_of_image_generators
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank (θ₁).ker.mod = R₁) (x : (Z₁).X)
    (hm : (LinearMap.range (θ₁ x)).spanFinrank ≤ genericRank (θ₁).range.mod) : x ∉ bad₁ := by
  have := free_image_of_spanFinrank_le θ₁ (hN).ft x hm
  rw [A.last_ambient_saturation_eq_kernel hu hr.le]
  exact notMem_rankBad_of_flat_image (W₁).u (J₁) (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) θ₁
    (X.T.B.grading_kernel_fp C₁ (ModSh.VB.fp hB) k₁) hN hr x inferInstance

/-- A single generic-rank comparison suffices if the contraction fills the
whole graded piece. This does not require any stalkwise generator counts. -/
theorem window_rankBad_empty_of_full_piece
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank N₁ = R₁) : bad₁ = ∅ :=
  rankBad_eq_empty_of_full (W₁).u (J₁) (W₁).source
    (X.windowRead_detects h j hb ht (W₁).index h0) (e₁) hN (A.ambient_rank hu) hr

private theorem generated_iff_of_no_generic_drop
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hn : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite → x ∉ bad₁) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) ↔
      ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
        Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) := by
  rw [A.window_sat_generated_higher_iff hu j hb ht ha c hj h0]
  refine ⟨And.left, fun hΔ ↦ ⟨hΔ, ?_⟩⟩
  intro K hk hi hout hs hco hinf
  have hg := hi.isGenericPoint_genericPoint hk
  have hnot : hi.genericPoint ∉ Δ := fun hx ↦
    hout ((hg.mem_closed_set_iff X.T.B.snc_w_compl.isClosed).mp hx)
  exact (hn _ hnot (hco _ hg.mem) (hg.def.symm ▸ hinf) (hs hg.mem)).elim

/-- Arbitrary dimension, no rank-drop stratum test, no boundary assumption
on the quotient, and no condition at isolated exceptional points. -/
theorem window_sat_generated_iff_flat_quotient
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hf : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite →
      Module.Flat ((Z₁).X.𝒪 x) ((S₁).quotient x)) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) ↔
      ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
        Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) :=
  A.generated_iff_of_no_generic_drop hu j hb ht ha c hj h0 fun x hx hd hi ↦
    A.window_rankBad_notMem_of_flat_quotient hu j hb ht ha c h0 x (hf x hx hd hi)

/-- An alternative using only the ranks and minimal generator counts of
the last Higgs map. Neither the quotient nor the bad locus occurs in the tests. -/
theorem window_sat_generated_iff_image_generators
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank (θ₁).ker.mod = R₁)
    (hm : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite →
      (LinearMap.range (θ₁ x)).spanFinrank ≤ genericRank (θ₁).range.mod) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) ↔
      ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
        Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) :=
  A.generated_iff_of_no_generic_drop hu j hb ht ha c hj h0 fun x hx hd hi ↦
    A.window_rankBad_notMem_of_image_generators hu j hb ht ha c h0 hr x (hm x hx hd hi)

/-- Full ambient rank leaves only the original boundary, in any dimension. -/
theorem window_sat_generated_iff_full_piece
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank N₁ = R₁) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) ↔
      ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
        Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) := by
  apply A.generated_iff_of_no_generic_drop hu j hb ht ha c hj h0
  rw [A.window_rankBad_empty_of_full_piece hu j hb ht ha c h0 hr]
  exact fun x _ _ _ ↦ Set.notMem_empty x

local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "P₁" => ClosedBranchPowers (Z := Z₁) B₀ Δ (A.lastKernelForms hu)
local notation "U₁" => A.lastPlucker hu
local notation "L₂" => (X.T.lastDet C₁ i₁ hi₁ hL hB)⁻¹

/-- At a boundary point it suffices to split in the kernel instead of in
the whole graded piece. No generic equality of the two ranks is used. -/
theorem lastPlucker_notMem_of_flat (x : (Z₁).X)
    (hf : Module.Flat ((Z₁).X.𝒪 x) ((K₁).quotient x)) : x ∉ baseLocus U₁ :=
  saturationMinor_notMem_of_flat (Z₁).π j₁ (X.T.B.grading_kernel_fp C₁ (ModSh.VB.fp hB) k₁)
    K₁ (Twisted.lastSaturation.eq_def X.T C₁ i₁ hi₁ hL hB)
    (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB).ft (X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB)
    (A.lastKernelForms hu) D₁ (lastKernelForms.eq_def A hu)
    (Twisted.lastSatDet.eq_def X.T C₁ i₁ hi₁ hL hB) x hf

/-- No determinant positivity input. The two flatness conditions are on
*different* quotients, and neither one is imposed at closed or divisorial
points. The only section test is on kernel forms on the original labels. -/
theorem window_sat_generated_of_kernel_branches
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hf : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite →
      Module.Flat ((Z₁).X.𝒪 x) ((S₁).quotient x))
    (hk : ∀ x ∈ Δ, 1 < Order.coheight x → (closure {x}).Infinite →
      Module.Flat ((Z₁).X.𝒪 x) ((K₁).quotient x)) (hp : P₁) :
    ∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated := by
  apply (A.window_sat_generated_iff_flat_quotient hu j hb ht ha c hj h0 hf).mpr
  refine hp.strata (U₁) ?_
  intro x hx hinf hx'
  exact A.lastPlucker_notMem_of_flat hu x (hk x hx (A.lastPlucker_codim hu x hx') hinf) hx'

/-- When the contraction fills the terminal kernel generically, the
boundary quotient test disappears. Only the minimal generator counts of
the Higgs image in the interior and the closed-point branch tests remain. -/
theorem window_sat_generated_of_kernel_image
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank (θ₁).ker.mod = R₁)
    (hm : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite →
      (LinearMap.range (θ₁ x)).spanFinrank ≤ genericRank (θ₁).range.mod) (hp : P₁) :
    ∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated := by
  apply (A.window_sat_generated_iff_image_generators hu j hb ht ha c hj h0 hr hm).mpr
  refine hp.strata (U₁) ?_
  rw [A.lastPlucker_full hu hr]
  exact fun x _ _ ↦ Set.notMem_empty x

/-- Full ambient rank dispenses with both local conditions. The forms are
still those of the actual kernel, not of a chosen substitute line. -/
theorem window_sat_generated_of_full_piece_branches
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank N₁ = R₁) (hp : P₁) :
    ∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated := by
  have hle : genericRank (θ₁).ker.mod ≤ R₁ := by
    let : Field ((Z₁).X.𝒪 (genericPoint (Z₁).X)) := inferInstanceAs (Field (Z₁).X.Fn)
    let := ((hN).ft (genericPoint (Z₁).X)).finite
    exact (Submodule.finrank_le ((θ₁).ker.stalk (genericPoint (Z₁).X))).trans hr.le
  have he : genericRank (θ₁).ker.mod = R₁ := by
    rw [← A.last_ambient_saturation_eq_kernel hu hle]
    exact A.ambient_rank hu
  apply (A.window_sat_generated_iff_full_piece hu j hb ht ha c hj h0 hr).mpr
  refine hp.strata (U₁) ?_
  rw [A.lastPlucker_full hu he]
  exact fun x _ _ ↦ Set.notMem_empty x

/-- Transfer through the effective discrepancy in its correct direction.
The second determinant is the one of the unsaturated terminal image. -/
theorem window_inverse_dets_and_cut
    (hg : ∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) :
    Approximable L₁ ∧ Approximable L₂ ∧ CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨T,hT⟩ := hg
  have hs : Approximable L₁ := Approximable.of_cofinal_twist (T := T) fun m ↦
    ⟨m, le_rfl, approximable_of_qEff (hT m).eff.qEff⟩
  refine ⟨hs, ?_, A.cut_of_generated_sat hu (T := T) hT⟩
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    hs.mul_eff (X.T.lastSatDet_div_lastDet C₁ i₁ hi₁ hL hB)

/-- Direct application to both inverse determinants and the canonical cut,
with no restriction on the dimension and no rank or boundary line tests. -/
theorem window_inverse_dets_of_kernel_image
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hr : genericRank (θ₁).ker.mod = R₁)
    (hm : ∀ x : (Z₁).X, x ∉ Δ → 1 < Order.coheight x → (closure {x}).Infinite →
      (LinearMap.range (θ₁ x)).spanFinrank ≤ genericRank (θ₁).range.mod) (hp : P₁) :
    Approximable L₁ ∧ Approximable L₂ ∧ CanonicalCut X.T.B.Z (pullLine X.j) :=
  A.window_inverse_dets_and_cut hu
    (A.window_sat_generated_of_kernel_image hu j hb ht ha c hj h0 hr hm hp)

end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
