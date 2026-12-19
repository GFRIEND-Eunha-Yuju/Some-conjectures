import DengRankRestriction
import DengStratumDescent
import DengWindowOpenCut

/-!
# Moving the exceptional divisor on a surface window

A proper integral stratum of the sheet has dimension at most one. For a curve
not contained in the original boundary, lift its generic point to a finite
smooth birational model. The coheight test on this model chooses the auxiliary
Cartier divisor *after* the curve; it need not be the divisor used for global
generation. Descend approximation to the reduced curve, without normality.
The positive-dimensional strata of the original boundary remain explicit tests.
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

namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Kahler
open private integral_stratum surface_eq from DengSatCollars

variable {Z : SchFT ℂ} {K D : Set Z.X} {A : Z.X.Line}

private theorem stratum_range {X : Scheme.{0}} {S : Set X} (hs : IsClosed S) :
    Set.range (boundaryIdeal S).subschemeι = S := by
  rw [Scheme.IdealSheafData.range_subschemeι, coe_support_boundaryIdeal, hs.closure_eq]

private theorem stratum_dim {X : Scheme.{0}} {S : Set X} (hs : IsClosed S) :
    topologicalKrullDim (boundaryIdeal S).subscheme = topologicalKrullDim ↥S := by
  let e := (boundaryIdeal S).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  have h := IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
  change topologicalKrullDim (boundaryIdeal S).subscheme =
    topologicalKrullDim ↥(Set.range (boundaryIdeal S).subschemeι) at h
  rwa [stratum_range hs] at h

/-- A strict closed integral stratum on an irreducible surface is at most a curve.
The generic point of the stratum loses at least one step of height. -/
theorem stratum_dim_le_one_of_surface [IrreducibleSpace Z.X]
    (dim : topologicalKrullDim Z.X ≤ 2) (hk : IsClosed K) (hi : IsIrreducible K)
    (hne : Kᶜ.Nonempty) : topologicalKrullDim ↥K ≤ 1 := by
  let i := (boundaryIdeal K).subschemeι
  have := integral_stratum hi
  let x := genericPoint (boundaryIdeal K).subscheme
  have hx : i x ∈ K := (stratum_range hk).subset ⟨x, rfl⟩
  have hlt : i x < genericPoint Z.X := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes _)) ?_
    intro hle
    have hg := (Scheme.le_iff_specializes.mp hle).mem_closed hk hx
    obtain ⟨z, hz⟩ := hne
    exact hz (((genericPoint_spec Z.X).mem_closed_set_iff hk).mp hg (Set.mem_univ z))
  have hd : Order.height (genericPoint Z.X) ≤ 2 := WithBot.coe_le_coe.mp
    ((Scheme.height_le_dim _).trans (by simpa using dim))
  have h1 : Order.height (i x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      ((Order.height_add_one_le hlt).trans hd)
  rw [← stratum_dim hk, Scheme.dim_eq_height (x := x) (fun y ↦ genericPoint_specializes y),
    (i ≫ Z.π).height_eq_resTrdeg, i.resTrdeg_comp_of_isPreimmersion, ← Z.π.height_eq_resTrdeg]
  exact_mod_cast h1

/-- Over ℂ the infinite-stratum convention of `window_exceptional_cut` agrees
with strictly positive Krull dimension. -/
theorem infinite_iff_stratum_dim_pos (hk : IsClosed K) :
    K.Infinite ↔ 0 < topologicalKrullDim ↥K := by
  constructor
  · intro h
    by_contra! hd
    rw [← stratum_dim hk] at hd
    let C := onComponent (Z := Z) (boundaryIdeal K)
    have := QuasiCompact.compactSpace_of_compactSpace C.π
    have := LocallyOfFiniteType.isLocallyNoetherian C.π
    have := IsLocallyArtinian.of_topologicalKrullDim_le_zero (X := C.X) hd
    have : Finite C.X := finite_of_compact_of_discrete
    apply h
    have hf := Set.finite_range (boundaryIdeal K).subschemeι
    rwa [stratum_range hk] at hf
  · intro hd hf
    have := LocallyOfFiniteType.jacobsonSpace Z.π
    have : JacobsonSpace K := JacobsonSpace.of_isClosedEmbedding hk.isClosedEmbedding_subtypeVal
    have : Finite K := hf.to_subtype
    have := JacobsonSpace.discreteTopology (closedPoints K).toFinite
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology K)

/-- There is no positivity test at a zero-dimensional integral stratum. -/
theorem approximable_stratum_dim_zero (hk : IsClosed K) (hi : IsIrreducible K)
    (hd : topologicalKrullDim ↥K ≤ 0) : Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have := integral_stratum hi
  rw [← stratum_dim hk] at hd
  let C := onComponent (Z := Z) (boundaryIdeal K)
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero (X := C.X) hd
  have : Subsingleton (boundaryIdeal K).subscheme := by
    have : DiscreteTopology (boundaryIdeal K).subscheme := inferInstanceAs (DiscreteTopology C.X)
    apply subsingleton_of_forall_eq (genericPoint (boundaryIdeal K).subscheme)
    intro x
    exact (specializes_iff_eq.mp (genericPoint_specializes x)).symm
  exact approximable_of_qEff (big_of_subsingleton _).qEff

/-- Transfer a smooth-curve test through the chosen point of a possibly singular
integral stratum. The point lifts since the finite dominant map is surjective. -/
theorem approximable_stratum_of_curve_test [IsProjective Z.π]
    (hk : IsClosed K) (hi : IsIrreducible K) (hd : topologicalKrullDim ↥K ≤ 1)
    {z : Z.X} (hz : z ∈ K)
    (test : ∀ {C : SchFT ℂ} [Smooth C.π] [ConnectedSpace C.X] [IsProjective C.π],
      ∀ μ : C ⟶ Z, topologicalKrullDim C.X ≤ 1 → z ∈ Set.range μ.hom →
        Approximable (μ.hom.lineMap A)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  let C := onComponent (Z := Z) (boundaryIdeal K)
  let i : C ⟶ Z := ⟨(boundaryIdeal K).subschemeι, rfl⟩
  have : IsIntegral C.X := integral_stratum hi
  have := IsProjective.isProper Z.π
  have : IsProper C.π := inferInstanceAs (IsProper ((boundaryIdeal K).subschemeι ≫ Z.π))
  have hc : topologicalKrullDim C.X ≤ 1 := (stratum_dim hk).le.trans hd
  have him : Set.range i.hom = K := stratum_range hk
  obtain ⟨x, hx⟩ := (show z ∈ Set.range i.hom by rwa [him])
  obtain ⟨Y, f, hr, hf, heq⟩ := exists_finite_curve_resolution C.π hc isClosed_empty
    (Set.nonempty_compl.mp ⟨x, Set.notMem_empty _⟩)
  have := hr.integral
  have := hr.projective
  have := IsProjective.isProper (f ≫ C.π)
  have := hr.snc.smooth
  have := hr.birat.isDominant
  have := Surjective.of_universallyClosed_of_isDominant f
  have : IsSFT (f ≫ C.π) := by constructor
  let P : SchFT ℂ := ⟨Y, f ≫ C.π⟩
  let μ : P ⟶ Z := ⟨f ≫ i.hom, by rw [Category.assoc, i.over]⟩
  obtain ⟨y, hy⟩ := f.surjective x
  have hp := test μ (heq.le.trans hc) ⟨y, (congrArg i.hom hy).trans hx⟩
  change Approximable ((f ≫ i.hom).lineMap A) at hp
  rw [Scheme.Hom.comp_lineMap] at hp
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  have := quasiSeparatedSpace_of_quasiSeparated C.π
  exact approximable_of_finite_birat hr.birat (L := i.hom.lineMap A) hp

/-- On a surface the tests within an SNC boundary are tests on just its
positive-dimensional labels, with their given scheme structures. -/
theorem surface_stratum_of_labels [IsIntegral Z.X] {ι : Type}
    {I : ι → Z.X.IdealSheafData} (dim : topologicalKrullDim Z.X ≤ 2)
    (hI : Z.π.SNC I) (hir : ∀ a, IsIrreducible ((I a).support : Set Z.X))
    (hD : ∀ x, x ∈ D ↔ ∃ a, x ∈ (I a).support)
    (hp : ∀ a, 0 < topologicalKrullDim (I a).subscheme →
      Approximable ((I a).subschemeι.lineMap A))
    (hk : IsClosed K) (hi : IsIrreducible K) (hs : K ⊆ D) (hinf : K.Infinite) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have hd : SNC Z.π D := ⟨ι, I, hI, hD⟩
  have hg := hi.isGenericPoint_genericPoint hk
  obtain ⟨a, ha⟩ := (hD _).mp (hs hg.mem)
  have hK : K ⊆ (I a).support := (hg.mem_closed_set_iff (I a).support.isClosed).mp ha
  obtain ⟨x, hx⟩ := hd.dense_compl.nonempty
  have he := surface_eq dim hk hi (I a).support.isClosed (hir a) hK
    ⟨x, fun h ↦ hx ((hD x).mpr ⟨a, h⟩)⟩ hinf
  have := hI.reduced_label a
  have hid : boundaryIdeal K = I a := by
    have e : (⟨closure K, isClosed_closure⟩ : TopologicalSpace.Closeds Z.X) = (I a).support :=
      SetLike.coe_injective (hk.closure_eq.trans he)
    exact (congrArg Scheme.IdealSheafData.vanishingIdeal e).trans
      (I a).vanishingIdeal_support_of_reduced
  have hpos := (infinite_iff_stratum_dim_pos (Z := Z) hk).mp hinf
  rw [← stratum_dim hk, hid] at hpos
  rw [hid]
  exact hp a hpos

/-- The generators survive restriction to every integral stratum. The twist
may then be removed on that stratum, whether or not it is normal. -/
theorem approximable_stratum_of_common_twist {T : Z.X.Line} (hi : IsIrreducible K)
    (hT : ∀ m : ℕ, (T * A ^ m).GloballyGenerated) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have := integral_stratum hi
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := QuasiCompact.compactSpace_of_compactSpace (boundaryIdeal K).subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (boundaryIdeal K).subschemeι
  apply Approximable.of_cofinal_twist (T := (boundaryIdeal K).subschemeι.lineMap T)
  intro m
  have hg := (hT m).pull (boundaryIdeal K).subschemeι
  rw [map_mul, map_pow] at hg
  exact ⟨m, le_rfl, approximable_of_qEff hg.eff.qEff⟩

#print axioms stratum_range
#print axioms stratum_dim
#print axioms stratum_dim_le_one_of_surface
#print axioms infinite_iff_stratum_dim_pos
#print axioms approximable_stratum_dim_zero
#print axioms approximable_stratum_of_curve_test
#print axioms surface_stratum_of_labels
#print axioms approximable_stratum_of_common_twist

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
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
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

/-- The actual inverse saturated determinant on a reduced, possibly singular
curve. The point witnessing the coheight bound need not be a complex point. -/
theorem window_sat_stratum_of_coheight
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    {K : Set (Z₁).X}
    (hk : IsClosed K) (hi : IsIrreducible K) (hd : topologicalKrullDim ↥K ≤ 1)
    (hx : ∃ z ∈ K, z ∉ Δ ∧ Order.coheight z ≤ 1) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹) := by
  obtain ⟨z, hz, hzD, hco⟩ := hx
  refine approximable_stratum_of_curve_test (Z := Z₁) hk hi hd hz ?_
  intro C _ _ _ μ hdim him
  obtain ⟨x, rfl⟩ := him
  exact A.window_sat_approximable_of_coheight hu j hb ht ha c hj h0 μ hdim ⟨x, hzD, hco⟩

/-- Given any proper closed integral stratum not contained in the original
boundary, use its *own* generic point. In dimension zero use no rank test. -/
theorem window_sat_stratum_off_boundary
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    {K : Set (Z₁).X}
    (hk : IsClosed K) (hi : IsIrreducible K) (hne : Kᶜ.Nonempty) (hout : ¬ K ⊆ Δ) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹) := by
  by_cases hp : 0 < topologicalKrullDim ↥K
  · have hg := hi.isGenericPoint_genericPoint hk
    have hco : Order.coheight hi.genericPoint ≤ 1 := coheight_surface dim (by
      rw [hg.def]
      exact (infinite_iff_stratum_dim_pos (Z := Z₁) hk).mpr hp)
    have hz : hi.genericPoint ∉ Δ := fun he ↦
      hout ((hg.mem_closed_set_iff X.T.B.snc_w_compl.isClosed).mp he)
    exact A.window_sat_stratum_of_coheight hu j hb ht ha c hj h0 hk hi
      (stratum_dim_le_one_of_surface (Z := Z₁) dim hk hi hne) ⟨_, hg.mem, hz, hco⟩
  · exact approximable_stratum_dim_zero (Z := Z₁) hk hi (le_of_not_gt hp)

/-- Enlarging the boundary to *any* proper set, in particular an auxiliary
Cartier divisor, adds no tests. The left side even includes the point strata. -/
theorem window_sat_surface_strata_iff
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    {B : Set (Z₁).X} (hbnd : Δ ⊆ B) (hne : Bᶜ.Nonempty) :
    (∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ B →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) ↔
    (∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) := by
  constructor
  · exact fun h K hk hi hs _ ↦ h K hk hi (hs.trans hbnd)
  intro h K hk hi hs
  by_cases hin : K ⊆ Δ
  · by_cases hinf : K.Infinite
    · exact h K hk hi hin hinf
    · exact approximable_stratum_dim_zero (Z := Z₁) hk hi (le_of_not_gt
        (fun hp ↦ hinf ((infinite_iff_stratum_dim_pos (Z := Z₁) hk).mpr hp)))
  · exact A.window_sat_stratum_off_boundary hu j hb ht ha c hj h0 dim hk hi
      (hne.mono (Set.compl_subset_compl.mpr hs)) hin

/-- Discharge the original `window_exceptional_cut` test. No positivity on
components introduced to cover the rank-drop locus is assumed. -/
theorem cut_of_window_surface
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    (hp : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨B, _, _, hsub, ⟨p, hp'⟩, _, hcut⟩ := A.window_exceptional_cut hu j hb ht ha c hj h0
  have htest := (A.window_sat_surface_strata_iff hu j hb ht ha c hj h0 dim hsub
    ⟨p.val.val.support, hp'⟩).mpr hp
  exact hcut (fun K hk hi hs _ ↦ htest K hk hi hs)

/-- Only positive-dimensional labels of the full *original* SNC boundary
need be tested. This is not a claim of positivity along that boundary. -/
theorem cut_of_window_surface_labels
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    (hp : ∀ a, 0 < topologicalKrullDim (X.T.B.boundary.J a).subscheme →
      Approximable ((X.T.B.boundary.J a).subschemeι.lineMap (D₁)⁻¹)) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  have hsnc : (Z₁).π.SNC X.T.B.boundary.J := X.T.B.μ.over ▸ X.T.B.boundary.hs
  apply A.cut_of_window_surface hu j hb ht ha c hj h0 dim
  intro K hk hi hs hinf
  rw [← complement_of_square X.T.B.square] at hs
  exact surface_stratum_of_labels (Z := Z₁) dim hsnc X.T.B.boundary.irred
    X.T.B.boundary.support hp hk hi hs hinf

/-- The original boundary tests are also necessary for a common generating
twist: restrict the generators, not just an effective divisor. -/
theorem window_sat_generated_surface_iff
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (D₁)⁻¹ ^ m).GloballyGenerated) ↔
    (∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) := by
  constructor
  · rintro ⟨T, hT⟩ K _ hi _ _
    exact approximable_stratum_of_common_twist (Z := Z₁) hi hT
  intro hp
  obtain ⟨U, hU, _, hr⟩ := A.window_projected_rank_open hu j hb ht ha c h0
  obtain ⟨B, hd, hc, hi, hu', hne⟩ := ExceptionalDivisor.exists_boundary (Y := Z₁)
    hU.op hU.nonempty hU.off
  have htest := (A.window_sat_surface_strata_iff hu j hb ht ha c hj h0 dim hi hne).mpr hp
  exact X.window_generated_extra h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK) (hN) hj
    (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    (D₂ := B) hi hd hc (fun q hq ↦ (hr q (by by_contra hn; exact hq (hu' hn))).2.2.ge)
    (fun K hk hir hs _ ↦ htest K hk hir hs)

/-- Approximation on the entire sheet, after removing the single fixed twist.
No implication from ambient approximation to boundary positivity is used. -/
theorem window_sat_approximable_surface
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (dim : topologicalKrullDim (Z₁).X ≤ 2)
    (hp : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) : Approximable (D₁)⁻¹ := by
  obtain ⟨T, hT⟩ := (A.window_sat_generated_surface_iff hu j hb ht ha c hj h0 dim).mpr hp
  exact Approximable.of_cofinal_twist (T := T) fun m ↦
    ⟨m, le_rfl, approximable_of_qEff (hT m).eff.qEff⟩

#print axioms window_sat_stratum_of_coheight
#print axioms window_sat_stratum_off_boundary
#print axioms window_sat_surface_strata_iff
#print axioms cut_of_window_surface
#print axioms cut_of_window_surface_labels
#print axioms window_sat_generated_surface_iff
#print axioms window_sat_approximable_surface

end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
