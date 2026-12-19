import DengStratumWindow

/-!
# Moving the exceptional divisor in arbitrary dimension

Normalize a reduced integral stratum before resolving the inverse image of a
moving exceptional divisor. On the normal model Hartogs descends effective
powers. Across the finite normalization we descend only big perturbations.
Every test on the resolution then comes from a strictly smaller closed image
on the original sheet. Noetherian induction removes auxiliary divisors.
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
open private integral_stratum from DengSatCollars
open private stratum_range from DengStratumWindow

section Birational
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- Dominant pullback of approximation. It is enough that the target admits
one big line; that line itself need not pull back to a big line. -/
theorem approximable_pull_dominant [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : Y ⟶ X) [IsDominant f] {H L : X.Line} (hH : Big H) (hL : Approximable L) :
    Approximable (f.lineMap L) := by
  apply Approximable.of_cofinal_twist (T := f.lineMap H)
  intro n
  have he := ((hL.big_mul_pow hH n).qEff).pull f
  rw [map_mul, map_pow] at he
  exact ⟨n, le_rfl, approximable_of_qEff he⟩

/-- A proper birational map to a normal locally Noetherian scheme descends
approximation, even when the target is not smooth. -/
theorem approximable_of_normal_birat [CompactSpace X] [IsLocallyNoetherian X] {f : Y ⟶ X} [IsProper f]
    (hn : ∀ x, IsIntegrallyClosed (X.Os x)) (hf : Birat f) {L : X.Line}
    (hl : Approximable (f.lineMap L)) : Approximable L := by
  intro H hH n
  obtain ⟨k, hk, m, hm, he⟩ := hl _ (hH.pull_birat hf) n
  refine ⟨k, hk, m, hm, ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, ← map_pow] at he
  obtain ⟨t, ht, y, hy⟩ := he
  let U := f ⁻¹ᵁ isoLocus f
  have hdvr : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) →
      x ∈ Set.range (f ∣_ isoLocus f ≫ (isoLocus f).ι) := by
    intro x hx
    obtain ⟨z,hz⟩ := (f ∣_ isoLocus f).surjective ⟨x,hf.mem_isoLocus_of_valuationRing x⟩
    exact ⟨z, congrArg (isoLocus f).ι hz⟩
  have hr := ht.pull U.ι
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← morphismRestrict_ι] at hr
  obtain ⟨a, ha, e⟩ := extends_of_dvr hn hdvr hr
  rw [morphismRestrict_ι, Scheme.Hom.comp_rawMap, RingHom.comp_apply] at e
  have : IsDominant U.ι := Opens.isDominant_ι hf.dense_preimage_isoLocus
  have : Nonempty U := U.ι.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion U.ι
  have heq : f.rawMap a = t := by
    apply (ha.pull f).eq_of_atGen_eq ht
    apply U.ι.mapFn.injective
    rw [← U.ι.atGen_rawMap, ← U.ι.atGen_rawMap, e]
  exact ⟨a, ha, f y, (f.isUnit_rawMap a y).mp (by rwa [heq])⟩

omit [IsIntegral Y] in
/-- Normalize in the residue field at the generic point. The initial
preimmersion is surjective on function fields, hence so is the finite map. -/
theorem exists_finite_normal_birat (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] :
    ∃ (N : Scheme.{0}) (g : N ⟶ X), IsIntegral N ∧ IsFinite g ∧ Birat g ∧
      ∀ x, IsIntegrallyClosed (N.Os x) := by
  let η := genericPoint X
  let a := (X.ptRes η).hom
  have : IsDominant a := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    change closure (Set.range (X.fromSpecResidueField η)) = Set.univ
    rw [Scheme.range_fromSpecResidueField]
    exact genericPoint_spec X
  have hf : IsFinite a.fromNormalization :=
    Scheme.Hom.finite_fromNormalization a π (π.fpAt _).essFiniteType_res
  have hd : IsDominant (a.toNormalization ≫ a.fromNormalization) := by
    rw [a.toNormalization_fromNormalization]; infer_instance
  have := IsDominant.of_comp a.toNormalization a.fromNormalization
  refine ⟨a.normalization, a.fromNormalization, inferInstance, hf,
    birat_iff_bijective_mapFn.mpr ⟨a.fromNormalization.mapFn.injective, ?_⟩,
    fun x ↦ (a.normal_normalization x).2⟩
  let u := a.toNormalization ≫ a.fromNormalization
  have : IsPreimmersion u := by
    dsimp only [u]; rw [a.toNormalization_fromNormalization]
    exact inferInstanceAs (IsPreimmersion (X.fromSpecResidueField η))
  have hsurj : Function.Surjective (a.toNormalization ≫ a.fromNormalization).mapFn := by
    intro b
    obtain ⟨c, hc⟩ := u.stalkMap_surjective (genericPoint _) b
    refine ⟨X.toFn _ c, ?_⟩
    rw [Scheme.Hom.mapFn_toFn, Scheme.toFn_genericPoint]
    exact hc
  rw [Scheme.Hom.mapFn_comp] at hsurj
  exact Function.Surjective.of_comp_left hsurj a.toNormalization.mapFn.injective

end Birational

variable {Z : SchFT ℂ} [IsProjective Z.π] {A : Z.X.Line} {K D : Set Z.X}

/-- Pull back from the *reduced image* of a proper integral source. Its
map to this image is dominant, even when some fibres have positive dimension. -/
theorem approximable_of_reduced_image {Y : Scheme.{0}} [IsIntegral Y]
    (u : Y ⟶ Z.X) [IsProper u]
    (h : Approximable ((boundaryIdeal (Set.range u)).subschemeι.lineMap A)) :
    Approximable (u.lineMap A) := by
  have hi : IsIrreducible (Set.range u) := by
    simpa using (IrreducibleSpace.isIrreducible_univ Y).image u u.continuous.continuousOn
  have := integral_stratum hi
  let i := (boundaryIdeal (Set.range u)).subschemeι
  have hr : Set.range i = Set.range u := stratum_range u.isClosedMap.isClosed_range
  obtain ⟨v, hv⟩ := IsClosedImmersion.exists_lift_of_reduced u i hr.ge
  have : IsDominant v := by
    apply (isDominant_iff v).mpr
    apply Function.Surjective.denseRange
    intro x
    obtain ⟨y, hy⟩ := hr.subset ⟨x, rfl⟩
    exact ⟨y, i.isClosedEmbedding.injective (show (v ≫ i) y = i x by rwa [hv])⟩
  have := IsProjective.isProper Z.π
  have := QuasiCompact.compactSpace_of_compactSpace (u ≫ Z.π)
  have := quasiSeparatedSpace_of_quasiSeparated (u ≫ Z.π)
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple Z.π
  rw [← hv, Scheme.Hom.comp_lineMap]
  exact approximable_pull_dominant v (hH.pull_affine i).big h

/-- One induction step for a closed integral stratum not contained in `D`.
Resolve only after finite normalization. The image of each upstairs stratum
lies in `K ∩ D`; in particular no hypothesis is being made on `K` itself. -/
theorem approximable_stratum_of_proper_substrata (hk : IsClosed K) (hi : IsIrreducible K)
    (hd : IsClosed D) (hout : ¬ K ⊆ D) {φ : Z.ratPt → ℝ}
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ)
    (hp : ∀ L : Set Z.X, IsClosed L → IsIrreducible L → L ⊂ K → L ⊆ D → L.Infinite →
      Approximable ((boundaryIdeal L).subschemeι.lineMap A)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  let i := (boundaryIdeal K).subschemeι
  have := integral_stratum hi
  have := IsProjective.isProper Z.π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (i ≫ Z.π)
  obtain ⟨N, g, hN, hg, hg', hn⟩ := exists_finite_normal_birat (i ≫ Z.π)
  have := hg'.isDominant
  have := Surjective.of_universallyClosed_of_isDominant g
  let π := g ≫ i ≫ Z.π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hc := hd.preimage (g ≫ i).continuous
  have hne : (g ≫ i) ⁻¹' D ≠ Set.univ := by
    intro heq
    apply hout
    rw [← stratum_range hk]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := g.surjective x
    exact (show y ∈ (g ≫ i) ⁻¹' D by rw [heq]; trivial)
  obtain ⟨Y, f, hr⟩ := exists_resolves π hc hne
  have := hr.integral
  have := hr.projective
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  have := hr.snc.smooth
  have : IsSFT (f ≫ π) := by constructor
  let P : SchFT ℂ := ⟨Y, f ≫ π⟩
  let μ : P ⟶ Z := ⟨f ≫ g ≫ i, by simp only [Category.assoc]; rfl⟩
  have hcar : (boundaryIdeal (μ.hom ⁻¹' D)).IsCartier := hr.snc.isCartier
  have htest (L : Set P.X) (hl : IsClosed L) (hir : IsIrreducible L)
      (hsub : L ⊆ μ.hom ⁻¹' D) (_ : L.Infinite) :
      Approximable ((boundaryIdeal L).subschemeι.lineMap (μ.hom.lineMap A)) := by
    let j := (boundaryIdeal L).subschemeι
    let u := j ≫ μ.hom
    have := integral_stratum hir
    have : IsProper (μ.hom ≫ Z.π) := by rw [μ.over]; exact IsProjective.isProper P.π
    have := IsProper.of_comp μ.hom Z.π
    have hc' := u.isClosedMap.isClosed_range
    have hi' : IsIrreducible (Set.range u) := by
      simpa using (IrreducibleSpace.isIrreducible_univ _).image u u.continuous.continuousOn
    have hK : Set.range u ⊆ K := by
      rintro _ ⟨x, rfl⟩
      exact (stratum_range hk).subset ⟨g (f (j x)), rfl⟩
    have hD : Set.range u ⊆ D := by
      rintro _ ⟨x, rfl⟩
      exact hsub ((stratum_range hl).subset ⟨x, rfl⟩)
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
    apply approximable_of_reduced_image (Z := Z) u
    by_cases hinf : (Set.range u).Infinite
    · exact hp _ hc' hi' ⟨hK, fun h' ↦ hout (h'.trans hD)⟩ hD hinf
    · exact approximable_stratum_dim_zero (Z := Z) hc' hi' (le_of_not_gt
        (fun hpos ↦ hinf ((infinite_iff_stratum_dim_pos (Z := Z) hc').mpr hpos)))
  obtain ⟨T, hT⟩ := generated_of_strata (Z := P) (hd.preimage μ.hom.continuous) hcar
    (fun y hy ↦ (h (μ.pt y) hy).pullback μ) (hs.pullback μ hd hcar) htest
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType P.π
  have hμ : Approximable (μ.hom.lineMap A) :=
    Approximable.of_cofinal_twist (T := T) fun n ↦
      ⟨n, le_rfl, approximable_of_qEff (hT n).eff.qEff⟩
  change Approximable ((f ≫ g ≫ i).lineMap A) at hμ
  rw [Scheme.Hom.comp_lineMap, Scheme.Hom.comp_lineMap] at hμ
  exact approximable_of_finite_birat hg' (approximable_of_normal_birat hn hr.birat hμ)

/-- The exceptional locus `D` need not be Cartier. It suffices that around
each point of its complement one can move the divisor used for the weight.
Only positive-dimensional strata in `K ∩ D` are tested, never `K` itself. -/
theorem approximable_stratum_of_moving (hk : IsClosed K) (hi : IsIrreducible K)
    (hout : ¬ K ⊆ D)
    (move : ∀ z ∈ K, z ∉ D → ∃ (B : Set Z.X) (φ : Z.ratPt → ℝ),
      IsClosed B ∧ z ∉ B ∧
      (∀ y : Z.ratPt, y.val.support ∉ B → Good (frames (Z.holLine cxPt A)) φ y) ∧
      SlowAtEdge B A φ)
    (hp : ∀ L : Set Z.X, IsClosed L → IsIrreducible L → L ⊂ K → L ⊆ D → L.Infinite →
      Approximable ((boundaryIdeal L).subschemeι.lineMap A)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType Z.π
  suffices aux : ∀ L : TopologicalSpace.Closeds Z.X, (L : Set Z.X) ⊆ K →
      IsIrreducible (L : Set Z.X) → ¬ (L : Set Z.X) ⊆ D →
      Approximable ((boundaryIdeal (L : Set Z.X)).subschemeι.lineMap A) from
    aux ⟨K, hk⟩ Set.Subset.rfl hi hout
  intro L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro hLK hL hLD
    obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hLD
    obtain ⟨B, φ, hb, hzb, hg, hs⟩ := move z (hLK hz) hz'
    refine approximable_stratum_of_proper_substrata (Z := Z) L.isClosed hL hb
      (fun hsub ↦ hzb (hsub hz)) hg hs ?_
    intro M hm hir hlt _ hinf
    by_cases hmd : M ⊆ D
    · exact hp M hm hir (hlt.trans_le hLK) hmd hinf
    · exact ih ⟨M, hm⟩ hlt (hlt.1.trans hLK) hir hmd

section Sections
variable {Y : Scheme.{0}} (i : Y ⟶ Z.X) [IsClosedImmersion i]

omit [IsProjective Z.π] in
/-- A single section on a larger (even reducible) closed scheme suffices on
all reduced substrata meeting its nonvanishing locus. No dominance of the
inclusion of the substratum in the larger scheme is required. -/
theorem approximable_stratum_of_parent_section (hk : IsClosed K) (hi : IsIrreducible K)
    (hsub : K ⊆ Set.range i) {m : ℕ} (hm : 0 < m) {s : Y.Raw}
    (hs : (i.lineMap A ^ m).Reg s) {y : Y} (hy : i y ∈ K) (hu : IsUnit (s y)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have := integral_stratum hi
  let j := (boundaryIdeal K).subschemeι
  have hr : Set.range j = K := stratum_range hk
  obtain ⟨v, hv⟩ := IsClosedImmersion.exists_lift_of_reduced j i (hr.le.trans hsub)
  obtain ⟨x, hx⟩ := hr.ge hy
  have he : v x = y := i.isClosedEmbedding.injective (show (v ≫ i) x = i y by rwa [hv])
  have h := hs.pull v
  rw [map_pow, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hv] at h
  exact approximable_of_qEff ⟨m, hm, v.rawMap s, h, x, (v.isUnit_rawMap s x).mpr (by rwa [he])⟩

/-- Pointwise stable base locus of positive powers on the parent. In
particular `i` can be a boundary label or the reduced actual rank-drop set. -/
def parentBase (A : Z.X.Line) : Set Z.X :=
  {x | x ∈ Set.range i ∧ ∀ (m : ℕ), 0 < m → ∀ s : Y.Raw, (i.lineMap A ^ m).Reg s →
    ∀ y : Y, i y = x → ¬ IsUnit (s y)}

omit [IsProjective Z.π] in
/-- Only strata contained in the parent base locus require another argument. -/
theorem approximable_stratum_off_parentBase (hk : IsClosed K) (hi : IsIrreducible K)
    (hsub : K ⊆ Set.range i) (hout : ¬ K ⊆ parentBase i A) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hout
  by_contra h
  apply hx'
  refine ⟨hsub hx, fun m hm s hs y hy hu ↦ h ?_⟩
  exact approximable_stratum_of_parent_section (Z := Z) i hk hi hsub hm hs (hy.symm ▸ hx) hu

omit [IsProjective Z.π] [IsClosedImmersion i] in
/-- The vanishing set of any one positive-power section bounds the residual
locus. A single section with finitely many zeros eliminates all tests. -/
theorem parentBase_subset_zeros {m : ℕ} (hm : 0 < m) {s : Y.Raw}
    (hs : (i.lineMap A ^ m).Reg s) : parentBase i A ⊆ i '' {y | ¬ IsUnit (s y)} := by
  rintro _ ⟨⟨y, rfl⟩, hx⟩
  exact ⟨y, hx m hm s hs y rfl, rfl⟩

omit [IsProjective Z.π] [IsClosedImmersion i] in
theorem parentBase_empty_of_generated {m : ℕ} (hm : 0 < m)
    (hg : (i.lineMap A ^ m).GloballyGenerated) : parentBase i A = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨y, rfl⟩, hx⟩
  obtain ⟨s, hs, hu⟩ := hg y
  exact hx m hm s hs y rfl hu

/-- A single positive-power section with finitely many zeros off `D`.
The power may vary between different parent schemes. -/
def SectionAway (A : Z.X.Line) (D : Set Z.X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ s : Y.Raw, (i.lineMap A ^ m).Reg s ∧
    {y : Y | i y ∉ D ∧ ¬ IsUnit (s y)}.Finite

omit [IsProjective Z.π] [IsClosedImmersion i] in
theorem SectionAway.finite_base (hs : SectionAway i A D) :
    (parentBase i A \ D).Finite := by
  obtain ⟨m, hm, s, hs, hf⟩ := hs
  refine (hf.image i).subset ?_
  rintro x ⟨hx, hd⟩
  obtain ⟨y, hy, rfl⟩ := parentBase_subset_zeros i hm hs hx
  exact ⟨y, ⟨hd, hy⟩, rfl⟩

end Sections

/-- On an irreducible closed set, test the generic point of the *set*,
not the generic point of either exceptional locus. -/
private theorem subset_either {X : Scheme.{0}} {K D B : Set X} (hk : IsClosed K)
    (hi : IsIrreducible K) (hd : IsClosed D) (hb : IsClosed B) (hs : K ⊆ D ∪ B) :
    K ⊆ D ∨ K ⊆ B := by
  have hg := hi.isGenericPoint_genericPoint hk
  exact (hs hg.mem).imp (hg.mem_closed_set_iff hd).mp (hg.mem_closed_set_iff hb).mp

omit [IsProjective Z.π] in
/-- A positive-dimensional irreducible stratum has infinitely many closed
points off any proper closed part. Finiteness of a set of scheme points
alone does not imply that it is closed. -/
theorem infinite_closedPoints_off (hk : IsClosed K) (hi : IsIrreducible K)
    (hd : IsClosed D) (hout : ¬ K ⊆ D) (hinf : K.Infinite) :
    ((K \ D) ∩ closedPoints Z.X).Infinite := by
  have := LocallyOfFiniteType.jacobsonSpace Z.π
  intro hf
  let F := (K \ D) ∩ closedPoints Z.X
  have hF : IsClosed F := by
    have hcl := hf.isClosed_biUnion (f := fun x ↦ ({x} : Set Z.X))
      (fun _ hx ↦ mem_closedPoints_iff.mp hx.2)
    simpa only [Set.biUnion_of_singleton] using hcl
  have hsub : K ⊆ D ∪ F := by
    rw [← JacobsonSpace.closure_inter_closedPoints hk]
    refine closure_minimal ?_ (hd.union hF)
    rintro x ⟨hx, hc⟩
    exact or_iff_not_imp_left.mpr fun hn ↦ ⟨⟨hx, hn⟩, hc⟩
  exact hinf (hf.subset ((subset_either hk hi hd hF hsub).resolve_left hout))

/-- Reduced ambient ideal of a component of a closed locus. -/
def componentParent {X : Scheme.{0}} {B : Set X} (C : Set ↥B) : X.IdealSheafData :=
  boundaryIdeal (Subtype.val '' C)

omit [IsProjective Z.π] in
/-- No compatibility of the sections on distinct components is necessary:
one component containing the generic point contains the entire stratum. -/
theorem stratum_in_component (hk : IsClosed K) (hi : IsIrreducible K)
    (hd : IsClosed D) (hs : K ⊆ D) :
    ∃ C ∈ irreducibleComponents ↥D, K ⊆ Set.range (componentParent C).subschemeι := by
  have hg := hi.isGenericPoint_genericPoint hk
  let x : D := ⟨hi.genericPoint, hs hg.mem⟩
  have hc := irreducibleComponent_mem_irreducibleComponents x
  have hcl := hd.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hc)
  refine ⟨irreducibleComponent x, hc, ?_⟩
  rw [componentParent, stratum_range hcl]
  exact (hg.mem_closed_set_iff hcl).mp ⟨x, mem_irreducibleComponent, rfl⟩

#print axioms approximable_pull_dominant
#print axioms approximable_of_normal_birat
#print axioms exists_finite_normal_birat
#print axioms approximable_of_reduced_image
#print axioms approximable_stratum_of_proper_substrata
#print axioms approximable_stratum_of_moving
#print axioms approximable_stratum_of_parent_section
#print axioms parentBase
#print axioms approximable_stratum_off_parentBase
#print axioms parentBase_subset_zeros
#print axioms parentBase_empty_of_generated
#print axioms SectionAway
#print axioms SectionAway.finite_base
#print axioms infinite_closedPoints_off
#print axioms componentParent
#print axioms stratum_in_component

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

local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "J₁" => X.windowRead h j hb ht (BlockRead.Matched.index W₁)
local notation "bad₁" => rankBad (BlockRead.Matched.u W₁) (J₁) S₁ R₁
local notation "g₁" => GramBound.plucker X.T.B.Z.π hK hrK hN (ι₁)
local notation "φ₁" => GramBound.weight (BlockRead.Matched.u W₁) (J₁) (g₁)
local notation "L₁" => (D₁)⁻¹

/-- In any dimension a stratum meeting the genuine good locus needs only
strictly smaller tests on the original boundary and on the actual saturated
rank-drop closure. No successor-rank assumption is needed for this step. -/
theorem window_sat_stratum_off_rankBad
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    {K : Set (Z₁).X} (hk : IsClosed K) (hi : IsIrreducible K) (hout : ¬ K ⊆ Δ ∪ bad₁)
    (hΔ : ∀ L : Set (Z₁).X, IsClosed L → IsIrreducible L → L ⊂ K → L ⊆ Δ → L.Infinite →
      Approximable ((boundaryIdeal L).subschemeι.lineMap L₁))
    (hr : ∀ L : Set (Z₁).X, IsClosed L → IsIrreducible L → L ⊂ K → ¬ L ⊆ Δ →
      L ⊆ bad₁ → L.Infinite → Approximable ((boundaryIdeal L).subschemeι.lineMap L₁)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) := by
  have hd : IsClosed Δ := X.T.B.snc_w_compl.isClosed
  refine approximable_stratum_of_moving (Z := Z₁) hk hi hout ?_ ?_
  · intro z _ hz
    obtain ⟨B, hB', hc, hs, hz', hread⟩ := exists_rank_boundary_at
      (W₁).u (J₁) (S₁) (R₁) hd hz
    have hbnd : Δ ⊆ B := fun _ hx ↦ hs (Or.inl hx)
    exact ⟨B, φ₁, hB', hz', X.window_weight_extra h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK)
      (hN) hj (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB)
      (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) hbnd hB' hc hread⟩
  · intro L hl hir hlt hsub hinf
    by_cases hld : L ⊆ Δ
    · exact hΔ L hl hir hlt hld hinf
    · exact hr L hl hir hlt hld
        ((subset_either hl hir hd (show IsClosed (bad₁) from isClosed_closure) hsub).resolve_left hld)
        hinf

/-- A point of coheight at most one outside the boundary guarantees avoidance.
All residual rank tests have coheight strictly greater than one *everywhere*.
In particular they are not tests on auxiliary divisorial components. -/
theorem window_sat_stratum_of_coheight_higher
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    {K : Set (Z₁).X} (hk : IsClosed K) (hi : IsIrreducible K)
    (hx : ∃ z ∈ K, z ∉ Δ ∧ Order.coheight z ≤ 1)
    (hΔ : ∀ L : Set (Z₁).X, IsClosed L → IsIrreducible L → L ⊂ K → L ⊆ Δ → L.Infinite →
      Approximable ((boundaryIdeal L).subschemeι.lineMap L₁))
    (hr : ∀ L : Set (Z₁).X, IsClosed L → IsIrreducible L → L ⊂ K → ¬ L ⊆ Δ →
      L ⊆ bad₁ → (∀ z ∈ L, 1 < Order.coheight z) → L.Infinite →
      Approximable ((boundaryIdeal L).subschemeι.lineMap L₁)) :
    Approximable ((boundaryIdeal K).subschemeι.lineMap L₁) := by
  have hcod := A.window_rankBad_codim hu j hb ht ha c h0
  refine A.window_sat_stratum_off_rankBad hu j hb ht ha c hj hk hi ?_ hΔ ?_
  · obtain ⟨z, hz, hzd, hco⟩ := hx
    exact fun hsub ↦ hco.not_gt (hcod z ((hsub hz).resolve_left hzd))
  · exact fun L hl hir hlt hld hs ↦ hr L hl hir hlt hld hs (fun z hz ↦ hcod z (hs hz))

/-- Exact criterion for one twist on the entire sheet, in arbitrary dimension.
In the reverse direction the extra Cartier divisor is chosen for generation
only; the test on any one of its strata may use other divisors. -/
theorem window_sat_generated_higher_iff
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0) :
    (∃ T : (Z₁).X.Line, ∀ m : ℕ, (T * (L₁) ^ m).GloballyGenerated) ↔
    (∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁)) ∧
    (∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → ¬ K ⊆ Δ → K ⊆ bad₁ →
      (∀ z ∈ K, 1 < Order.coheight z) → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁)) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨fun K _ hi _ _ ↦ approximable_stratum_of_common_twist (Z := Z₁) hi hT,
      fun K _ hi _ _ _ _ ↦ approximable_stratum_of_common_twist (Z := Z₁) hi hT⟩
  rintro ⟨hΔ, hr⟩
  have hcod := A.window_rankBad_codim hu j hb ht ha c h0
  obtain ⟨U, hU, _, hread⟩ := A.window_projected_rank_open hu j hb ht ha c h0
  obtain ⟨B, hd, hc, hi, hu', _⟩ := ExceptionalDivisor.exists_boundary (Y := Z₁)
    hU.op hU.nonempty hU.off
  refine X.window_generated_extra h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK) (hN) hj
    (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    (D₂ := B) hi hd hc (fun q hq ↦ (hread q (by by_contra hn; exact hq (hu' hn))).2.2.ge) ?_
  intro K hk hir _ hinf
  by_cases hout : K ⊆ Δ ∪ bad₁
  · by_cases hkd : K ⊆ Δ
    · exact hΔ K hk hir hkd hinf
    have hkb := (subset_either hk hir X.T.B.snc_w_compl.isClosed
      (show IsClosed (bad₁) from isClosed_closure) hout).resolve_left hkd
    exact hr K hk hir hkd hkb (fun z hz ↦ hcod z (hkb hz)) hinf
  · exact A.window_sat_stratum_off_rankBad hu j hb ht ha c hj hk hir hout
      (fun L hl hi' _ ↦ hΔ L hl hi') (fun L hl hi' _ hld hs ↦
        hr L hl hi' hld hs (fun z hz ↦ hcod z (hs hz)))

/-- The common twist also gives approximation of the actual inverse
saturated determinant itself, without restricting it to the boundary. -/
theorem window_sat_approximable_higher
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hΔ : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁))
    (hr : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → ¬ K ⊆ Δ → K ⊆ bad₁ →
      (∀ z ∈ K, 1 < Order.coheight z) → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁)) : Approximable L₁ := by
  obtain ⟨T, hT⟩ := (A.window_sat_generated_higher_iff hu j hb ht ha c hj h0).mpr ⟨hΔ, hr⟩
  exact Approximable.of_cofinal_twist (T := T) fun m ↦
    ⟨m, le_rfl, approximable_of_qEff (hT m).eff.qEff⟩

/-- Cut in arbitrary dimension. These are tests on the original sheet,
not tests on the auxiliary Cartier boundary or on its resolution. -/
theorem cut_of_window_higher
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hΔ : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁))
    (hr : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → ¬ K ⊆ Δ → K ⊆ bad₁ →
      (∀ z ∈ K, 1 < Order.coheight z) → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁)) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨T, hT⟩ := (A.window_sat_generated_higher_iff hu j hb ht ha c hj h0).mpr ⟨hΔ, hr⟩
  exact A.cut_of_generated_sat hu (T := T) hT

local notation "B₀" => X.T.B.boundary.J

/-- Only strata in the stable base loci of the individual parents remain.
For the original boundary take its given labels; for rank drop take the
reduced irreducible components. Sections need not glue across overlaps. -/
theorem cut_of_window_higher_base
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hΔ : ∀ (a : Fin X.T.B.boundary.n) (K : Set (Z₁).X), IsClosed K → IsIrreducible K →
      K ⊆ Δ → K ⊆ parentBase (Z := Z₁) (B₀ a).subschemeι L₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁))
    (hr : ∀ C ∈ irreducibleComponents ↥(bad₁), ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K →
      ¬ K ⊆ Δ → K ⊆ bad₁ → (∀ z ∈ K, 1 < Order.coheight z) →
      K ⊆ parentBase (Z := Z₁) (componentParent C).subschemeι L₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap L₁)) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  apply A.cut_of_window_higher hu j hb ht ha c hj h0
  · intro K hk hi hs hinf
    have hd : ∀ x, x ∈ Δ ↔ ∃ a, x ∈ (B₀ a).support := by
      rw [← complement_of_square X.T.B.square]
      exact X.T.B.boundary.support
    have hg := hi.isGenericPoint_genericPoint hk
    obtain ⟨a, ha'⟩ := (hd _).mp (hs hg.mem)
    have hsub : K ⊆ Set.range (B₀ a).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact (hg.mem_closed_set_iff (B₀ a).support.isClosed).mp ha'
    by_cases hx : K ⊆ parentBase (Z := Z₁) (B₀ a).subschemeι L₁
    · exact hΔ a K hk hi hs hx hinf
    exact approximable_stratum_off_parentBase (Z := Z₁) _ hk hi hsub hx
  · intro K hk hi hout hs hco hinf
    obtain ⟨C, hc, hsub⟩ := stratum_in_component (Z := Z₁) hk hi isClosed_closure hs
    by_cases hx : K ⊆ parentBase (Z := Z₁) (componentParent C).subschemeι L₁
    · exact hr C hc K hk hi hout hs hco hx hinf
    exact approximable_stratum_off_parentBase (Z := Z₁) _ hk hi hsub hx

/-- Finitely many *closed* base points on each original label suffice.
For each rank component count only closed base points off the original
boundary. No condition is imposed on zero-dimensional parents. -/
theorem cut_of_window_higher_finite_base
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hΔ : ∀ a : Fin X.T.B.boundary.n, (Set.range (B₀ a).subschemeι).Infinite →
      (parentBase (Z := Z₁) (B₀ a).subschemeι L₁ ∩ closedPoints (Z₁).X).Finite)
    (hr : ∀ C ∈ irreducibleComponents ↥(bad₁), (Set.range (componentParent C).subschemeι \ Δ).Infinite →
      ((parentBase (Z := Z₁) (componentParent C).subschemeι L₁ \ Δ) ∩ closedPoints (Z₁).X).Finite) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  apply A.cut_of_window_higher_base hu j hb ht ha c hj h0
  · intro a K hk hi _ hs hinf
    have hf := hΔ a (hinf.mono fun _ hx ↦ (hs hx).1)
    have hin := infinite_closedPoints_off (Z := Z₁) hk hi isClosed_empty
      (fun hh ↦ hinf (Set.finite_empty.subset hh)) hinf
    exact (hin (hf.subset fun _ hx ↦ ⟨hs hx.1.1, hx.2⟩)).elim
  · intro C hc K hk hi hout _ _ hs hinf
    have hin := infinite_closedPoints_off (Z := Z₁) hk hi X.T.B.snc_w_compl.isClosed hout hinf
    have hf := hr C hc (hin.mono fun _ hx ↦ ⟨(hs hx.1.1).1, hx.1.2⟩)
    exact (hin (hf.subset fun _ hx ↦ ⟨⟨hs hx.1.1, hx.1.2⟩, hx.2⟩)).elim

/-- A sufficient test using only one section per relevant parent. Powers
and sections can vary independently. Zeros on the old boundary are ignored
for the rank components, but not for the original labels themselves. -/
theorem cut_of_window_higher_sections
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (h0 : (W₁).index = last₀ → ∃ y, (𝒞 y).m.rankAtCenter (upper₀) = 0)
    (hΔ : ∀ a : Fin X.T.B.boundary.n, (Set.range (B₀ a).subschemeι).Infinite →
      SectionAway (Z := Z₁) (B₀ a).subschemeι L₁ ∅)
    (hr : ∀ C ∈ irreducibleComponents ↥(bad₁), (Set.range (componentParent C).subschemeι \ Δ).Infinite →
      SectionAway (Z := Z₁) (componentParent C).subschemeι L₁ Δ) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  apply A.cut_of_window_higher_finite_base hu j hb ht ha c hj h0
  · intro a hinf
    exact (SectionAway.finite_base _ (hΔ a hinf)).subset fun _ hx ↦ ⟨hx.1, Set.notMem_empty _⟩
  · intro C hc hinf
    exact (SectionAway.finite_base _ (hr C hc hinf)).subset Set.inter_subset_left

#print axioms window_sat_stratum_off_rankBad
#print axioms window_sat_stratum_of_coheight_higher
#print axioms window_sat_generated_higher_iff
#print axioms window_sat_approximable_higher
#print axioms cut_of_window_higher
#print axioms cut_of_window_higher_base
#print axioms cut_of_window_higher_finite_base
#print axioms cut_of_window_higher_sections

end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
