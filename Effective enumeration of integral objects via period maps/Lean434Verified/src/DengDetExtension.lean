import DengTorsionDet
import DengLastDet

/-! # Extension of top exterior forms to the actual determinant

The map out of the determinant is evaluation on a line-valued functional
on the torsion-free wedge. Regularity is checked in a local frame of the
*target*, not by assuming divisibility or freeness of the source.

For a coherent ambient sheaf, the inverse image of the generic range is
proved coherent and identified with the ordinary stalkwise saturation.
The determinant of the actual terminal image maps nontrivially to that of
its saturation. This comparison transports sufficient positivity tests;
it does not supply a positivity estimate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open KernelSym
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace TorsionDet
variable {X : Scheme.{0}} [IsIntegral X] {M N E : ModSh.{0,0,0} X.𝒪}
    {L B : X.Line} {r : ℕ}
local notation "η" => genericPoint X

private lemma gen_germ {x : X} {f : ∀ y, M y →ₗ[X.𝒪 y] N y}
    (hf : M.HomRegAt N x f) (v : M x) :
    (genericGen x).actMod N (f x v) = f η ((genericGen x).actMod M v) := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  rw [(genericGen x).actMod_regAt hs]
  exact (genericGen x).actMod_regAt (hf.regAt hs)

private lemma gen_hom (f : M.Hom N) (x : X) (v : M x) :
    (genericGen x).actMod N (f x v) = f η ((genericGen x).actMod M v) :=
  gen_germ (f.homRegAt x) v

private theorem line_ext {f g : M.Hom L.toMod} (he : f η = g η) : f = g := by
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦ ?_)
  apply (L.vb x).generic_injective
  rw [gen_hom, gen_hom, he]

/-- Every line-valued morphism kills the full kernel of generization. -/
theorem torsion_le_ker (f : M.Hom L.toMod) : torsion M ≤ f.ker := by
  refine ModSh.Sub.le_def.mpr fun x v hv ↦ ?_
  change (genericGen x).actMod M v = 0 at hv
  change f x v = 0
  apply (L.vb x).generic_injective
  rw [gen_hom, hv, map_zero, map_zero]

omit [IsIntegral X] in
/-- Evaluate a section of the bidual on a line-valued functional, writing
that functional in a local frame to check regularity. -/
def evalLine (h : M.FP) (hd : (h.ihom X.𝒪.self).FP) (f : M.Hom L.toMod) :
    (hull h hd).Hom L.toMod where
  stalk x := LinearMap.applyₗ (f x : Dual (X.𝒪 x) (M x))
  good := by
    refine Sheets.map_of_regAt fun x s hs ↦ ?_
    obtain ⟨a, ha⟩ := L.exists_frame' x
    apply LineBundle.toMod_regAt.mpr
    apply ha.frame_iff.mpr
    let c : X.𝒪.Raw := (a⁻¹).val
    let l : ∀ y, Dual (X.𝒪 y) (M y) := fun y ↦ f y
    let b : (h.ihom X.𝒪.self).Raw := fun y ↦ c y • l y
    have hb : (h.ihom X.𝒪.self).RegAt x b := by
      refine h.regAt_ihom_iff.mpr fun t ht ↦ ?_
      exact ha.frame_iff.mp (LineBundle.toMod_regAt.mp (f.regAt ht))
    have he := hd.regAt_ihom_iff.mp hs b hb
    change X.𝒪.RegAt x (fun y ↦ s y (c y • l y)) at he
    simp only [map_smul] at he
    exact he

section Universal
variable (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hr : genericRank E = r)

/-- The extension of a top form, first through the torsion quotient and
then by evaluation on its sheaf double dual. -/
def extend (f : (E.exterior r).Hom L.toMod) : (detLine π hE hr).toMod.Hom L.toMod :=
  (evalLine (wedgeImage_fp π hE hr) (wedgeDual_fp π hE hr)
    ((torsion _).liftQ f (torsion_le_ker f))).comp (detEquiv π hE hr).toHom

@[simp] theorem extend_comp_detMap (f : (E.exterior r).Hom L.toMod) :
    (extend π hE hr f).comp (detMap π hE hr) = f := by
  let g := (torsion _).liftQ f (torsion_le_ker f)
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦ ?_)
  exact detMap_eval π hE hr x v (g x)

theorem comp_detMap_injective :
    Injective (fun g : (detLine π hE hr).toMod.Hom L.toMod ↦ g.comp (detMap π hE hr)) := by
  intro g g' he
  refine line_ext (LinearMap.ext fun w ↦ ?_)
  obtain ⟨v, rfl⟩ := (detMap_generic_bijective π hE hr).surjective w
  exact congrArg (fun f ↦ f.stalk η v) he

/-- Universal property for all line targets, including the zero morphism. -/
theorem detMap_universal (f : (E.exterior r).Hom L.toMod) :
    ∃! g : (detLine π hE hr).toMod.Hom L.toMod, g.comp (detMap π hE hr) = f :=
  ⟨extend π hE hr f, extend_comp_detMap π hE hr f,
    fun _ he ↦ comp_detMap_injective π hE hr (he.trans (extend_comp_detMap π hE hr f).symm)⟩

/-- The two Hom groups are additively isomorphic via precomposition. -/
def detMapEquiv (L : X.Line) : (detLine π hE hr).toMod.Hom L.toMod ≃+
    (E.exterior r).Hom L.toMod where
  toFun g := g.comp (detMap π hE hr)
  invFun := extend π hE hr
  left_inv _ := comp_detMap_injective π hE hr (extend_comp_detMap π hE hr _)
  right_inv := extend_comp_detMap π hE hr
  map_add' _ _ := rfl

/-- Nonzero maps of line bundles correspond to sections nonzero generically. -/
theorem eff_iff_hom : Eff (L / B) ↔ ∃ g : B.toMod.Hom L.toMod, g ≠ 0 := by
  rw [div_eq_mul_inv, mul_comm, eff_iff_atGen]
  constructor
  · rintro ⟨s, hs, hn⟩
    let g : B.toMod.Hom L.toMod := ModSh.homOfLine s (fun x _ ↦ hs x)
    refine ⟨g, fun hz ↦ hn ?_⟩
    have h : g η (1 : X.𝒪 η) = 0 := by rw [hz]; rfl
    change (1 : X.Os η) * s η = 0 at h
    rwa [one_mul] at h
  · rintro ⟨g, hg⟩
    refine ⟨ModSh.lineCoeff g, fun x ↦ ModSh.twRegOn_lineCoeff g (Set.mem_univ x), ?_⟩
    intro hz
    change ModSh.lineCoeff g η = 0 at hz
    apply hg
    refine line_ext (LinearMap.ext fun a ↦ ?_)
    rw [← ModSh.lineCoeff_apply, hz, smul_zero]
    rfl

theorem eff_div_detLine_iff (L : X.Line) : Eff (L / detLine π hE hr) ↔
    ∃ f : (E.exterior r).Hom L.toMod, f ≠ 0 := by
  rw [eff_iff_hom]
  let e := detMapEquiv π hE hr L
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨e g, (map_ne_zero_iff _ e.injective).mpr hg⟩,
    fun ⟨f, hf⟩ ↦ ⟨e.symm f, (map_ne_zero_iff _ e.symm.injective).mpr hf⟩⟩

theorem eff_div_detLine (f : (E.exterior r).Hom L.toMod) (hf : f ≠ 0) :
    Eff (L / detLine π hE hr) := (eff_div_detLine_iff π hE hr L).mpr ⟨f, hf⟩

/-- Optimizing over all nonzero top forms gives precisely the condition
with the actual determinant. No bigness hypothesis on `B` is required. -/
theorem big_div_detLine_iff (B : X.Line) : Big (B / detLine π hE hr) ↔
    ∃ L : X.Line, ∃ f : (E.exterior r).Hom L.toMod, f ≠ 0 ∧ Big (B / L) := by
  constructor
  · exact fun h ↦ ⟨_, detMap π hE hr, detMap_ne π hE hr, h⟩
  · rintro ⟨L, f, hf, h⟩
    simpa only [div_mul_div_cancel] using h.mul_eff (eff_div_detLine π hE hr f hf)

end Universal

section Saturation

/-- Generic elements of a finite type sheaf admit a common denominator at
any prescribed point. No quasi-coherence is necessary in this direction. -/
private theorem clear_generic (hM : M.FT) (x : X) (v : M η) :
    ∃ c : X.𝒪 x, c ≠ 0 ∧ ∃ w : M x,
      (genericGen x).actMod M w = (genericGen x).actRing X.𝒪 c • v := by
  obtain ⟨ι, hι, hgen⟩ := hM x
  obtain ⟨p, hp, hs⟩ := ModSh.genAt_iff.mp hgen
  have he : Surjective (p η) := (genericGen x).mem_of_nhds hs
  obtain ⟨u, rfl⟩ := he v
  let := (X.generizationOs (X.genericSpecializes x)).toAlgebra
  let := X.genericFraction x
  let z : ι → X.Os η := fun i ↦ u i
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (X.Os x)) z
  let j := (genericGen x).actRing X.𝒪
  have hn : (c.val : X.Os x) ≠ 0 := nonZeroDivisors.ne_zero c.property
  refine ⟨c.val, hn, ?_⟩
  have hu : j c.val • u ∈ Set.range (Finsupp.mapRange j (map_zero j)) := by
    rw [Finsupp.range_mapRange]
    intro i
    obtain ⟨a, ha⟩ := hc i
    refine ⟨a, ?_⟩
    rw [Finsupp.smul_apply, smul_eq_mul]
    dsimp only [j]
    rw [(genericGen x).actRing_𝒪, (genericGen x).actRing_𝒪]
    rw [Algebra.smul_def] at ha
    exact ha
  obtain ⟨w, hw⟩ := hu
  refine ⟨p x w, ?_⟩
  rw [gen_germ hp, ← map_smul]
  exact congrArg (p η) ((Finsupp.ext fun i ↦ (genericGen x).actMod_free w i).trans hw)

/-- For a finitely presented sheaf, a germ zero generically is killed by
a nonzero scalar. Clear denominators in the local module of relations. -/
private theorem kill_generic_zero (hM : M.FP) (x : X) (v : M x)
    (hv : (genericGen x).actMod M v = 0) : ∃ c : X.𝒪 x, c ≠ 0 ∧ c • v = 0 := by
  obtain ⟨ι, κ, hι, hκ, hp⟩ := hM x
  obtain ⟨g, f, hg, hf, hs, he⟩ := ModSh.presAt_iff.mp hp
  obtain ⟨u, rfl⟩ := hs.self_of_nhds v
  rw [gen_germ hg] at hv
  have e : Exact (f η) (g η) := (genericGen x).mem_of_nhds he
  obtain ⟨a, ha⟩ := (e _).mp hv
  obtain ⟨c, hc, w, hw⟩ := clear_generic (X.𝒪.vb_free κ).ft x a
  refine ⟨c, hc, ?_⟩
  rw [← map_smul]
  refine (he.self_of_nhds _).mpr ⟨w, ?_⟩
  apply (X.𝒪.vb_free ι x).generic_injective
  rw [gen_germ hf, hw, map_smul, ha, map_smulₛₗ]

/-- The inverse image of an arbitrary generic subspace in a coherent
ambient sheaf is coherent. Clear the entire generic quotient matrix at
once in the internal Hom, then take its kernel in a neighborhood. -/
theorem fromGeneric_fp [IsLocallyNoetherian X] (hM : M.FP)
    (P : Submodule (X.𝒪 η) (M η)) : (fromGeneric M P).mod.FP := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hM.ft η).finite
  let ι := Fin (finrank (X.𝒪 η) (M η ⧸ P))
  let F := X.𝒪.free ι
  let e : (M η ⧸ P) ≃ₗ[X.𝒪 η] F η := (finBasis (X.𝒪 η) (M η ⧸ P)).repr
  let q : M η →ₗ[X.𝒪 η] F η := e.toLinearMap.comp P.mkQ
  let S := fromGeneric M P
  intro x
  obtain ⟨a, ha, w, hw⟩ := clear_generic (ihom_fp hM (X.𝒪.vb_free ι).fp).ft x q
  obtain ⟨g, hg, rfl⟩ := (hM.ihom F).exists_regAt w
  rw [(genericGen x).actMod_regAt hg] at hw
  let c := (genericGen x).actRing X.𝒪 a
  have hc : c ≠ 0 := (map_ne_zero_iff _ (genericGen x).actRing_𝒪_injective).mpr ha
  have hh : M.HomRegAt F x g := hM.regAt_ihom.mp hg
  have hex : ∀ᶠ y in 𝓝 x, Exact (S.subtype y) (g y) := by
    filter_upwards [hh.eventually] with y hy v
    rw [← (map_eq_zero_iff ((genericGen y).actMod F)
      (X.𝒪.vb_free ι y).generic_injective), gen_germ hy, hw]
    change c • e (P.mkQ ((genericGen y).actMod M v)) = 0 ↔ _
    rw [smul_eq_zero, or_iff_right hc, map_eq_zero_iff e e.injective]
    change Submodule.Quotient.mk ((genericGen y).actMod M v) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨t, rfl⟩; exact t.property⟩
  have hi := Eventually.of_forall (f := 𝓝 x) S.subtype_injective
  exact ModSh.FPAt.of_injective (S.subtype.homRegAt x) hi
    (.of_left_exact (S.subtype.homRegAt x) hh hi hex (hM.qc x) ((X.𝒪.vb_free ι).qc x)) (hM x)

variable (i : E.Hom M)

/-- Actual inverse image inside `M` of the generic range, not an abstract
sheaf equipped with a comparison. -/
abbrev saturation : M.Sub := fromGeneric M (LinearMap.range (i η))

def toSaturation : E.Hom (saturation i).mod :=
  i.codRestrict (saturation i) fun x v ↦ ⟨_, (gen_hom i x v).symm⟩

@[simp] theorem subtype_toSaturation : (saturation i).subtype.comp (toSaturation i) = i := rfl

theorem toSaturation_injective (x : X) (hi : Injective (i x)) :
    Injective (toSaturation i x) := fun _ _ h ↦ hi (congrArg ((saturation i).subtype x) h)

private theorem gen_self (v : M η) : (genericGen η).actMod M v = v := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  exact (genericGen η).actMod_regAt hs

theorem toSaturation_generic_surjective : Surjective (toSaturation i η) := by
  rintro ⟨v, hv⟩
  change (genericGen η).actMod M v ∈ LinearMap.range (i η) at hv
  rw [gen_self] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w, (saturation i).subtype_injective η hw⟩

theorem saturation_rank (hi : Injective (i η)) :
    genericRank (saturation i).mod = genericRank E :=
  (LinearEquiv.ofBijective (toSaturation i η)
    ⟨toSaturation_injective i η hi, toSaturation_generic_surjective i⟩).finrank_eq.symm

/-- The quotient by the saturated image embeds stalkwise into its generic fiber. -/
theorem saturation_quotient_injective (x : X) :
    Injective ((genericGen x).actMod (saturation i).quotient) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨v, rfl⟩ := (saturation i).mkQ_surjective x z
  rw [gen_hom] at hz
  have hv := (Submodule.Quotient.mk_eq_zero ((saturation i).stalk η)).mp hz
  change (genericGen η).actMod M ((genericGen x).actMod M v) ∈ LinearMap.range (i η) at hv
  rw [gen_self] at hv
  exact (Submodule.Quotient.mk_eq_zero ((saturation i).stalk x)).mpr hv

theorem saturation_quotient_torsionFree (x : X) :
    Module.IsTorsionFree (X.𝒪 x) ((saturation i).quotient x) := by
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  refine isTorsionFree_iff_smul_eq_zero.mpr fun c v hv ↦ ?_
  have h := congrArg ((genericGen x).actMod (saturation i).quotient) hv
  rwa [map_smulₛₗ, map_zero, smul_eq_zero, map_eq_zero_iff _
    (genericGen x).actRing_𝒪_injective, map_eq_zero_iff _ (saturation_quotient_injective i x)] at h

/-- Ordinary stalkwise saturation: membership iff a nonzero multiple is
in the original image. Even the ambient sheaf need not be torsion-free. -/
theorem mem_saturation_iff (hE : E.FT) (hM : M.FP) (x : X) (v : M x) :
    v ∈ (saturation i).stalk x ↔ ∃ a : X.𝒪 x, a ≠ 0 ∧ a • v ∈ LinearMap.range (i x) := by
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, ha, w, hw⟩ := clear_generic hE x u
    have he : (genericGen x).actMod M (a • v - i x w) = 0 := by
      rw [map_sub, map_smulₛₗ, gen_hom, hw, map_smul, hu, sub_self]
    obtain ⟨b, hb, heq⟩ := kill_generic_zero hM x _ he
    refine ⟨b * a, mul_ne_zero hb ha, b • w, ?_⟩
    rw [smul_sub, sub_eq_zero] at heq
    rw [map_smul, mul_smul, heq]
  · rintro ⟨a, ha, w, hw⟩
    apply (Submodule.Quotient.mk_eq_zero ((saturation i).stalk x)).mp
    have ht := saturation_quotient_torsionFree i x
    refine ((isTorsionFree_iff_smul_eq_zero.mp ht) a ((saturation i).mkQ x v) ?_).resolve_left ha
    rw [← map_smul, ← hw]
    exact (Submodule.Quotient.mk_eq_zero ((saturation i).stalk x)).mpr (toSaturation i x w).property

/-- Saturating inside the kernel of a morphism to a bundle gives the same
subsheaf as saturating inside the whole domain. -/
theorem saturation_in_ker (f : M.Hom N) (hN : N.VB) (j : E.Hom f.ker.mod) :
    (f.ker.subtype.comp (saturation j).subtype).range = saturation (f.ker.subtype.comp j) := by
  refine ModSh.Sub.ext (funext fun x ↦ Submodule.ext fun v ↦ ?_)
  constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨t, ht⟩ := hw
    refine ⟨t, ?_⟩
    change f.ker.subtype η (j η t) = (genericGen x).actMod M (f.ker.subtype x w)
    rw [gen_hom, ht]
  · rintro ⟨t, ht⟩
    change f.ker.subtype η (j η t) = (genericGen x).actMod M v at ht
    have hv : f x v = 0 := by
      apply (hN x).generic_injective
      rw [gen_hom, ← ht, map_zero]
      exact (j η t).property
    let w : f.ker.mod x := ⟨v, hv⟩
    refine ⟨⟨w, t, f.ker.subtype_injective η ?_⟩, rfl⟩
    rw [← gen_hom]
    exact ht

end Saturation

section Comparison
variable (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hM : M.FT)
    (hr : genericRank E = r) (hs : genericRank M = r)

/-- Functorial map on determinants between sheaves of the same generic rank. -/
def detArrow (i : E.Hom M) : (detLine π hE hr).toMod.Hom (detLine π hM hs).toMod :=
  extend π hE hr ((detMap π hM hs).comp (i.exterior r))

@[simp] theorem detArrow_comp_detMap (i : E.Hom M) :
    (detArrow π hE hM hr hs i).comp (detMap π hE hr) =
      (detMap π hM hs).comp (i.exterior r) := extend_comp_detMap π hE hr _

@[simp] theorem detArrow_id : detArrow π hE hE hr hr (.id E) = .id _ := by
  apply comp_detMap_injective π hE hr
  dsimp only
  rw [detArrow_comp_detMap, ModSh.Hom.exterior_id]
  rfl

theorem detArrow_comp (hN : N.FT) (ht : genericRank N = r) (j : M.Hom N) (i : E.Hom M) :
    detArrow π hE hN hr ht (j.comp i) =
      (detArrow π hM hN hs ht j).comp (detArrow π hE hM hr hs i) := by
  apply comp_detMap_injective π hE hr
  dsimp only
  rw [detArrow_comp_detMap, ModSh.Hom.exterior_comp, ModSh.Hom.comp_assoc,
    detArrow_comp_detMap, ← ModSh.Hom.comp_assoc (detArrow π hM hN hs ht j),
    detArrow_comp_detMap, ModSh.Hom.comp_assoc]

/-- The determinant comparison is surjective at every DVR where the
underlying map is surjective, and in particular at the generic point. -/
theorem detArrow_surjective_of_pid (i : E.Hom M) (x : X) [IsPrincipalIdealRing (X.Os x)]
    (hi : Surjective (i x)) : Surjective (detArrow π hE hM hr hs i x) := by
  intro t
  obtain ⟨w, rfl⟩ := detMap_surjective_of_pid π hM hs x t
  have he : Surjective (i.exterior r x) := Wedge.map_surjective hi
  obtain ⟨v, rfl⟩ := he w
  exact ⟨detMap π hE hr x v, congrArg (fun g ↦ g.stalk x v) (detArrow_comp_detMap π hE hM hr hs i)⟩

theorem detArrow_ne (i : E.Hom M) (hi : Surjective (i η)) : detArrow π hE hM hr hs i ≠ 0 := by
  let : Field (X.Os η) := X.fieldGeneric
  obtain ⟨a, ha⟩ := detArrow_surjective_of_pid π hE hM hr hs i η hi
    (show (detLine π hM hs).toMod η from (1 : X.Os η))
  intro hz
  rw [hz] at ha
  exact zero_ne_one (show (0 : X.Os η) = 1 from ha)

theorem eff_div_of_generic_surjective (i : E.Hom M) (hi : Surjective (i η)) :
    Eff (detLine π hM hs / detLine π hE hr) :=
  eff_iff_hom.mpr ⟨_, detArrow_ne π hE hM hr hs i hi⟩

end Comparison

section SaturatedDet
variable (π : X ⟶ Sp ℂ) [Smooth π] (hM : M.FP) (i : E.Hom M)

include π hM in
theorem saturation_fp : (saturation i).mod.FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact fromGeneric_fp hM _

abbrev saturatedDetLine (hi : Injective (i η)) : X.Line :=
  detLine π (saturation_fp π hM i).ft (saturation_rank i hi)

/-- The correction for saturation has the effective sign `det(sat)/det`. -/
theorem eff_saturatedDetLine_div (hi : Injective (i η)) (hE : E.FT) :
    Eff (saturatedDetLine π hM i hi / detLine π hE (r := genericRank E) rfl) :=
  eff_div_of_generic_surjective π hE (saturation_fp π hM i).ft rfl (saturation_rank i hi)
    (toSaturation i) (toSaturation_generic_surjective i)

end SaturatedDet
end TorsionDet

#print axioms TorsionDet.detArrow_comp
#print axioms TorsionDet.detArrow_surjective_of_pid
#print axioms TorsionDet.saturation_in_ker
#print axioms TorsionDet.eff_saturatedDetLine_div
#print axioms TorsionDet.fromGeneric_fp
#print axioms TorsionDet.saturation_rank
#print axioms TorsionDet.saturation_quotient_torsionFree
#print axioms TorsionDet.mem_saturation_iff
#print axioms TorsionDet.detMap_universal
#print axioms TorsionDet.detMapEquiv
#print axioms TorsionDet.eff_div_detLine_iff
#print axioms TorsionDet.big_div_detLine_iff
end Positive.Active.Deng

/-! ## The actual terminal contraction inside the last Higgs kernel -/
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Set CategoryTheory.Limits Bridge434.Cech
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction.Twisted
open Deng Deng.TorsionDet Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

variable (T : r.Twisted W D l) {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "R₁" => T.lastRank C i hi hlen hb
local notation "I₁" => T.lastImage C i hi hlen hb
local notation "A₁" => T.B.twist D l

local notation "L₁" => T.lastDet C i hi hlen hb
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "K₁" => ModSh.Sub.mod (ModSh.Hom.ker θ₁)

/-- The existing terminal wedge, with no replacement of its target. -/
theorem lastWedge_universal {L : T.B.Z.X.Line} (v : ((I₁).exterior R₁).Hom L.toMod) :
    ∃! g : (L₁).toMod.Hom L.toMod, g.comp (T.lastWedge C i hi hlen hb) = v :=
  detMap_universal T.B.Z.π (T.lastImage_fp C i hi hlen hb).ft (r := R₁) rfl v

theorem last_residual_iff : Big (A₁ ^ R₁ / L₁) ↔
    ∃ L : T.B.Z.X.Line, ∃ v : ((I₁).exterior R₁).Hom L.toMod, v ≠ 0 ∧ Big (A₁ ^ R₁ / L) :=
  big_div_detLine_iff T.B.Z.π (T.lastImage_fp C i hi hlen hb).ft (r := R₁) rfl _

/-- Untwisted inclusion of the contraction image in the last kernel. -/
def lastInclusion : (I₁).Hom K₁ := sliceInclusion (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₁) (T.terminalMap C i hi hlen hb)

local notation "j₁" => T.lastInclusion C i hi hlen hb

theorem lastInclusion_injective (x : T.B.Z.X) : Function.Injective (j₁ x) :=
  sliceInclusion_injective (power_vb (sncn_of_dim T.B.active_snc).dim.cot.vb k₁) (T.terminalMap C i hi hlen hb) x

abbrev lastSaturation : (K₁).Sub := saturation j₁

local notation "S₁" => T.lastSaturation C i hi hlen hb

theorem lastSaturation_fp : (S₁).mod.FP :=
  saturation_fp T.B.Z.π (T.B.grading_kernel_fp C hb.fp k₁) j₁

theorem lastSaturation_rank : genericRank (S₁).mod = R₁ :=
  saturation_rank j₁ (T.lastInclusion_injective C i hi hlen hb _)

theorem mem_lastSaturation_iff (x : T.B.Z.X) (v : K₁ x) :
    v ∈ (S₁).stalk x ↔ ∃ a : T.B.Z.X.𝒪 x, a ≠ 0 ∧ a • v ∈ LinearMap.range (j₁ x) :=
  mem_saturation_iff j₁ (T.lastImage_fp C i hi hlen hb).ft (T.B.grading_kernel_fp C hb.fp k₁) x v

theorem lastSaturation_quotient_torsionFree (x : T.B.Z.X) :
    Module.IsTorsionFree (T.B.Z.X.𝒪 x) ((S₁).quotient x) :=
  saturation_quotient_torsionFree j₁ x

/-- Determinant of the saturated image, not the determinant of the kernel. -/
def lastSatDet : T.B.Z.X.Line :=
  detLine T.B.Z.π (T.lastSaturation_fp C i hi hlen hb).ft (T.lastSaturation_rank C i hi hlen hb)

local notation "D₁" => T.lastSatDet C i hi hlen hb

theorem lastSatDet_div_lastDet : Eff (D₁ / L₁) :=
  eff_saturatedDetLine_div T.B.Z.π (T.B.grading_kernel_fp C hb.fp k₁) j₁
    (T.lastInclusion_injective C i hi hlen hb _) (T.lastImage_fp C i hi hlen hb).ft

/-- The implication is only from the saturated test to the image test:
saturation may have a nontrivial divisorial cost. -/
theorem big_of_sat_residual (h : Big (A₁ ^ R₁ / D₁)) : Big (canonical T.B.Z.π) := by
  apply T.big_of_residual C i hi hlen hb
  simpa only [div_mul_div_cancel] using h.mul_eff (T.lastSatDet_div_lastDet C i hi hlen hb)

theorem big_of_sat_det_slope {b d : ℕ} (hs : b < R₁ * d)
    (h : Approximable (A₁ ^ b / D₁ ^ d)) : Big (canonical T.B.Z.π) := by
  apply T.big_of_det_slope C i hi hlen hb hs
  simpa only [div_pow, div_mul_div_cancel] using
    h.mul_eff ((T.lastSatDet_div_lastDet C i hi hlen hb).pow d)

theorem big_of_sat_det_dual (h : Approximable D₁⁻¹) : Big (canonical T.B.Z.π) := by
  apply T.big_of_det_dual C i hi hlen hb
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    h.mul_eff (T.lastSatDet_div_lastDet C i hi hlen hb)

#print axioms lastWedge_universal
#print axioms last_residual_iff
#print axioms lastSaturation_fp
#print axioms lastSaturation_rank
#print axioms mem_lastSaturation_iff
#print axioms lastSaturation_quotient_torsionFree
#print axioms lastSatDet_div_lastDet
#print axioms big_of_sat_residual
#print axioms big_of_sat_det_slope
#print axioms big_of_sat_det_dual
end Positive.Active.SelectedFrame.Restriction.Twisted
end
