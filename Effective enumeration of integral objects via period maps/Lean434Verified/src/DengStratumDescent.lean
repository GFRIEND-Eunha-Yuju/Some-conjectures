import DengStratumCurve
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

/-!
# Approximation on a possibly singular integral curve

A finite birational map need not descend individual sections over a nonnormal
base. On finitely many affine charts framing the two test lines, transport
module generators to the common function field. A single section of a power
of the big test line clears all these generators. Its cost is independent
of both exponents, so one extra power in the upstairs big test suffices to
descend bigness. We never use descent of bare rational effectivity.

Resolve the reduced inverse image of the bad locus. In dimension at most one
the modification is finite, so the smooth curve estimate descends to the
original integral curve, in particular to a reduced closed stratum.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.LineBundle

namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Kahler
open private integral_stratum from DengSatCollars

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

section FiniteBirational
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {f : Y ⟶ X}

/-- On an affine chart, clearing the finite list suffices for every rational
function regular on the inverse image. The multiplier may vary with the stalk. -/
private theorem affine_multipliers [IsFinite f] [IsDominant f] (hf : Birat f)
    (U : X.Opens) (hu : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    ∃ S : Set X.Fn, S.Finite ∧ ∀ x ∈ U, ∀ c : X.Fn,
      (∀ g ∈ S, c * g ∈ X.fnLocal x) → ∀ r : X.Fn,
      (∀ y, f y ∈ U → f.mapFn r ∈ Y.fnLocal y) → c * r ∈ X.fnLocal x := by
  obtain ⟨z, hz⟩ := hne
  have hη : f (genericPoint Y) ∈ U := by
    rw [f.genericPoint_map]
    exact (genericPoint_specializes z).mem_open U.isOpen hz
  let V := f ⁻¹ᵁ U
  let e := RingEquiv.ofBijective f.mapFn hf.bijective_mapFn
  let ρ := e.symm.toRingHom.comp (Y.germOs V (genericPoint Y) hη)
  let := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(X, U) Γ(Y, V) := IsFinite.finite_app f U hu
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(Y, V))
  refine ⟨Set.range (fun i => ρ (a i)), Set.finite_range _, ?_⟩
  intro x hx c hc r hr
  -- Scalars from the base act through the local ring at every point of U.
  have hρ (s : Γ(X, U)) : ρ ((f.app U) s) ∈ X.fnLocal x := by
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine ⟨X.germOs U x hx s, ?_⟩
    have eq (w : X) (hw : w ∈ U) : X.toFn w (X.germOs U w hw s) =
        (X.germToFunctionField U).hom s := X.algebraMap_germ_eq_germToFunctionField hw s
    rw [eq x hx, ← eq _ hη]
    apply e.injective
    change f.mapFn _ = e (e.symm _)
    rw [e.apply_symm_apply, f.mapFn_toFn, f.mapOs_germOs, Y.toFn_genericPoint]
    rfl
  have hall (b : Γ(Y, V)) : c * ρ b ∈ X.fnLocal x := by
    have hb : b ∈ Submodule.span Γ(X, U) (Set.range a) := by rw [ha]; trivial
    induction hb using Submodule.span_induction with
    | mem b h => obtain ⟨i, rfl⟩ := h; exact hc _ ⟨i, rfl⟩
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add b d _ _ hb hd => rw [map_add, mul_add]; exact add_mem hb hd
    | smul s b _ hb =>
      rw [Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem (hρ s) hb
  let t := (1 : Y.Line).extendFn (f.mapFn r)
  have ht : Y.RegOn (V : Set Y) t := fun y hy =>
    Y.regAt_𝒪.mp (regular_one.mpr (hr y hy)).regAt_extendFn
  obtain ⟨b, hb⟩ := ht.exists_section
  have he : ρ b = r := by
    apply e.injective
    change e (e.symm _) = f.mapFn r
    rw [e.apply_symm_apply]
    exact (hb (genericPoint Y) hη).trans (atGen_extendFn _ _)
  rw [← he]
  exact hall b

omit [IsIntegral X] in
private theorem affine_frames (L H : X.Line) (x : X) :
    ∃ (U : X.Opens) (u v : X.Rawˣ), x ∈ U ∧ IsAffineOpen U ∧
      ∀ z ∈ U, L.RegAt z u.val ∧ H.RegAt z v.val := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := H.exists_frame' x
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (hu.eventually.and hv.eventually)
  obtain ⟨U, ha, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨W, ho⟩) (x := x) hx
  exact ⟨U, u, v, hxU, ha, fun _ hz => hW (hsub hz)⟩

/-- Divide by the frame before applying the affine criterion, and restore it
afterwards. The local multiplier is the coefficient of the twisting section. -/
private theorem multiply_in_frame [IsDominant f] {M T : X.Line} {U : X.Opens} {x : X}
    (hx : x ∈ U) {w : X.Rawˣ} (hw : ∀ z ∈ U, M.RegAt z w.val)
    {s r : X.Fn} (hr : ∀ y, (f.lineMap M).Regular y (f.mapFn r))
    (hc : ∀ a : X.Fn, (∀ y, f y ∈ U → f.mapFn a ∈ Y.fnLocal y) →
      (T.coeff x * s) * a ∈ X.fnLocal x) : (T * M).Regular x (s * r) := by
  let b := X.atGen w.val
  have hb : b ≠ 0 := (w.isUnit.map X.atGen).ne_zero
  have hloc : T.Regular x (s * (b⁻¹ * r)) := by
    rw [LineBundle.Regular, ← mul_assoc]
    apply hc
    intro y hy
    have hh : M⁻¹.Regular (f y) b⁻¹ :=
      (hw _ hy).regular_inv (Pi.isUnit_iff.mp w.isUnit _)
    have hp := (hh.pull f).mul (hr y)
    rwa [map_inv, inv_mul_cancel, regular_one, ← map_mul] at hp
  have hg : M.Regular x b := (hw x hx).regular
  simpa only [mul_assoc, mul_comm r b, inv_mul_cancel_left₀ hb] using hloc.mul hg

/-- One twist descends all effective pullbacks in the two-parameter family.
It is independent of both exponents. -/
theorem fixed_twist_of_finite_birat [CompactSpace X] [QuasiSeparatedSpace X] [IsFinite f]
    (hf : Birat f) (L : X.Line) {H : X.Line} (hH : Big H) :
    ∃ m : ℕ, ∀ i j : ℕ, Eff (f.lineMap (L ^ i / H ^ j)) → Eff (H ^ m * (L ^ i / H ^ j)) := by
  have := hf.isDominant
  choose U u v hx hu hw using affine_frames L H
  choose S hS hclear using fun x => affine_multipliers hf (U x) (hu x) ⟨x, hx x⟩
  obtain ⟨I, _, hI⟩ := isCompact_univ.elim_nhds_subcover (fun x => (U x : Set X))
    (fun x _ => (U x).isOpen.mem_nhds (hx x))
  have hfin : (⋃ x ∈ (I : Set X), S x).Finite := I.finite_toSet.biUnion fun x _ => hS x
  -- Choose the common denominator before either exponent is given.
  obtain ⟨m, s, _, hs, hmul⟩ := (hH.eventually_ratios 1 hfin).exists
  simp only [mul_one] at hmul
  refine ⟨m, fun i j he => ?_⟩
  obtain ⟨r', hr', hr⟩ := eff_iff_regular.mp he
  obtain ⟨r, rfl⟩ := hf.bijective_mapFn.surjective r'
  have hne : r ≠ 0 := fun h => hr' (by rw [h, map_zero])
  refine eff_iff_regular.mpr ⟨_, mul_ne_zero hs hne, fun x => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
  let w := (u z) ^ i * ((v z) ^ j)⁻¹
  have hframe (y : X) (hy : y ∈ U z) : (L ^ i / H ^ j).RegAt y w.val := by
    obtain ⟨h₁, h₂⟩ := hw z y hy
    have h₂' : (H ^ j).RegAt y ((v z) ^ j).val := h₂.pow j
    rw [div_eq_mul_inv]
    exact (h₁.pow i).mul h₂'.inv
  refine multiply_in_frame hxz hframe hr (hclear z x hxz _ ?_)
  intro g hg
  obtain ⟨t, ht, heq⟩ := hmul g (Set.mem_iUnion₂.mpr ⟨z, hz, hg⟩)
  have ht' := (ht x).regular
  rwa [LineBundle.Regular, heq, mul_comm g, ← mul_assoc] at ht'

/-- Bigness descends along a finite birational morphism between integral schemes.
`H` is any big test line downstairs. No normality or smoothness is needed. -/
theorem big_of_finite_birat [CompactSpace X] [QuasiSeparatedSpace X] [IsFinite f]
    (hf : Birat f) {H L : X.Line} (hH : Big H) (hL : Big (f.lineMap L)) : Big L := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨m, hm⟩ := fixed_twist_of_finite_birat hf L hH
  -- Of the m + 1 powers subtracted upstairs, m pay for descent.
  obtain ⟨i, hi, he⟩ := hL.exists_eff_div (f.lineMap (H ^ (m + 1)))
  rw [← map_pow, ← map_div] at he
  have h := hm i (m + 1) he
  rw [pow_succ, ← mul_div_assoc, mul_div_mul_left_eq_div] at h
  exact (big_iff_exists_eff_div hH).mpr ⟨i, hi, h⟩

/-- Descend the *big perturbation* and only then pass to rational effectivity. -/
theorem approximable_of_finite_birat [CompactSpace X] [QuasiSeparatedSpace X] [IsFinite f]
    (hf : Birat f) {L : X.Line} (hl : Approximable (f.lineMap L)) : Approximable L := by
  intro B hB s
  refine ⟨2, by decide, (big_of_finite_birat hf hB ?_).qEff⟩
  rw [map_mul, map_pow, map_pow, ← pow_mul]
  exact hl.big_mul_pow (hB.pull_birat hf) (s * 2)

private theorem birat_dim_eq {k : Type} [Field k] (π : X ⟶ Sp k)
    [LocallyOfFiniteType π] [LocallyOfFiniteType (f ≫ π)] (hf : Birat f) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  have : Nonempty U := i.denseRange.nonempty
  have := isIntegral_of_isOpenImmersion i
  rw [Scheme.dim_eq_height (x := genericPoint Y) (fun y => genericPoint_specializes y),
    Scheme.dim_eq_height (x := genericPoint X) (fun x => genericPoint_specializes x),
    (f ≫ π).height_eq_resTrdeg, π.height_eq_resTrdeg,
    ← i.genericPoint_map, ← (i ≫ f).genericPoint_map,
    ← i.resTrdeg_comp_of_isPreimmersion, ← (i ≫ f).resTrdeg_comp_of_isPreimmersion,
    Category.assoc]

end FiniteBirational

/-- Resolve the given proper closed set. In dimension at most one the resulting
projective modification is finite, by the dense isomorphism locus. -/
theorem exists_finite_curve_resolution {k : Type} [Field k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp k) [IsProper π]
    (hdim : topologicalKrullDim X ≤ 1) {E : Set X} (he : IsClosed E) (hne : E ≠ Set.univ) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Resolves π E f ∧ IsFinite f ∧
      topologicalKrullDim Y = topologicalKrullDim X := by
  obtain ⟨Y, f, h⟩ := exists_resolves π he hne
  have := h.integral
  have := h.projective
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (f ≫ π)
  have heq := birat_dim_eq π h.birat
  refine ⟨Y, f, h, ?_, heq⟩
  exact Positive.Modification.finite_of_curve f (isoLocus f) (heq.le.trans hdim)
    h.birat.dense_preimage_isoLocus

variable {C Z : SchFT ℂ} {D K : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- The source may be a singular proper integral curve. Neither a marked
point nor a supplied normalization or resolution is required. -/
theorem approximable_pullback_integral_curve [IsIntegral C.X] [IsProper C.π] (μ : C ⟶ Z)
    (hdim : topologicalKrullDim C.X ≤ 1) (hd : IsClosed D) (him : ¬ Set.range μ.hom ⊆ D)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) : Approximable (μ.hom.lineMap A) := by
  have he := hd.preimage μ.hom.continuous
  have hne : (μ.hom ⁻¹' D)ᶜ.Nonempty := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp him
    exact ⟨x, hx⟩
  obtain ⟨Y, f, hr, hf, heq⟩ := exists_finite_curve_resolution C.π hdim he
    (Set.nonempty_compl.mp hne)
  have := hr.integral
  have := hr.projective
  have := IsProjective.isProper (f ≫ C.π)
  have := hr.snc.smooth
  have := hr.birat.isDominant
  have : IsSFT (f ≫ C.π) := by constructor
  let P : SchFT ℂ := ⟨Y, f ≫ C.π⟩
  let ν : P ⟶ Z := ⟨f ≫ μ.hom, by rw [Category.assoc, μ.over]⟩
  have hν : ¬ Set.range ν.hom ⊆ D := by
    obtain ⟨y, hy⟩ := f.denseRange.exists_mem_open he.isOpen_compl hne
    exact fun hh => hy (hh ⟨y, rfl⟩)
  have hp := approximable_pullback_curve ν (heq.le.trans hdim) hd hν h hs
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  have := quasiSeparatedSpace_of_quasiSeparated C.π
  apply approximable_of_finite_birat hr.birat
  change Approximable ((f ≫ μ.hom).lineMap A) at hp
  rw [Scheme.Hom.comp_lineMap] at hp
  exact hp

/-- Intrinsic version: only the reduced closed stratum has to be proper. -/
theorem approximable_stratum_curve_of_proper (hk : IsClosed K) (hi : IsIrreducible K)
    (hp : IsProper ((boundaryIdeal K).subschemeι ≫ Z.π)) (hdim : topologicalKrullDim ↥K ≤ 1)
    (hd : IsClosed D) (hout : ¬ K ⊆ D)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) : Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  let C := onComponent (Z := Z) (boundaryIdeal K)
  let i : C ⟶ Z := ⟨(boundaryIdeal K).subschemeι, rfl⟩
  have : IsIntegral C.X := integral_stratum hi
  have : IsProper C.π := hp
  have him : Set.range i.hom = K := by
    change Set.range (boundaryIdeal K).subschemeι = K
    rw [Scheme.IdealSheafData.range_subschemeι, coe_support_boundaryIdeal, hk.closure_eq]
  have hc : topologicalKrullDim C.X ≤ 1 := by
    let e := (boundaryIdeal K).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
    have heq : topologicalKrullDim C.X = topologicalKrullDim ↥(Set.range i.hom) :=
      IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
    rwa [heq, him]
  exact approximable_pullback_integral_curve i hc hd (by rwa [him]) h hs

/-- Test the restricted line on the reduced closed curve itself, not just
on its smooth projective model. -/
theorem approximable_stratum_curve [IsProjective Z.π] (hk : IsClosed K) (hi : IsIrreducible K)
    (hdim : topologicalKrullDim ↥K ≤ 1) (hd : IsClosed D) (hout : ¬ K ⊆ D)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) : Approximable ((boundaryIdeal K).subschemeι.lineMap A) := by
  have := IsProjective.isProper Z.π
  exact approximable_stratum_curve_of_proper hk hi inferInstance hdim hd hout h hs

#print axioms fixed_twist_of_finite_birat
#print axioms big_of_finite_birat
#print axioms approximable_of_finite_birat
#print axioms exists_finite_curve_resolution
#print axioms approximable_pullback_integral_curve
#print axioms approximable_stratum_curve_of_proper
#print axioms approximable_stratum_curve

end Positive.Active.Deng.SatSingular
end
