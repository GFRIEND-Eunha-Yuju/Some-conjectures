import DengCurvePeriod
import WholeSpreadCover
import WholeKCompatibility

/-! # Entire curves and rigidity in the original atlas

Use the discrete local fibres of Definition 1.2 via `atlas_entire_eq` and
`atlas_affine_eq`. No immersion, smooth locus, or global finiteness of the
period fibres is needed. Finiteness for a morphism *to* the atlas is a
separate way of transferring the obstruction to its source.
-/

noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Spread
open Positive Positive.PathGeneration Positive.TheoremSix
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    {X Y : SchFT ℂ} {n : ℕ}

namespace CurvePeriod

/-- Regard a dense entire curve as a one-dimensional affine parametrization. -/
theorem dense_affine_of_entire (p : ℂ → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) :
    ∃ q : Cn 1 → X.ratPt, (∀ z, HolAt q z) ∧ DenseRange q := by
  have hs : Function.Surjective (fun z : Cn 1 ↦ z 0) := fun x ↦ ⟨fun _ ↦ x, rfl⟩
  exact ⟨_, fun z ↦ (hp _).comp (regAt_apply 0),
    hd.comp hs.denseRange (continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt)⟩

end CurvePeriod

namespace RealLocalLift
attribute [local instance] ComplexAtlas.objFT ComplexAtlas.arrFT
variable (L : RealLocalLift J)
include L

/-- The punctured plane with its subtype plots; no extension across zero. -/
theorem atlas_punctured_eq (p : {z : ℂ // z ≠ 0} → J.obj.ratPt) (hp : ∀ z, HolAt p z)
    (x y : {z : ℂ // z ≠ 0}) : p x = p y := by
  let e (z : ℂ) : {z : ℂ // z ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have he (z) : HolAt e z := regAt_subtype.mpr (holAt_of_analyticAt analyticAt_cexp)
  have inv (t : {z : ℂ // z ≠ 0}) : e (Complex.log t.val) = t :=
    Subtype.ext (Complex.exp_log t.property)
  simpa only [Function.comp_apply, inv] using
    L.atlas_entire_eq (p ∘ e) (fun z ↦ (hp _).comp (he z)) (Complex.log x) (Complex.log y)

/-- The same result for the analytic points of the algebraic torus. -/
theorem atlas_Gm_hol_eq (q : (Gm ℂ).ratPt → J.obj.ratPt) (hq : ∀ z, HolAt q z)
    (x y : (Gm ℂ).ratPt) : q x = q y := by
  obtain ⟨p,hp,hs⟩ := CurvePeriod.gm_entire
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  exact L.atlas_entire_eq (q ∘ p) (fun z ↦ (hq _).comp (hp z)) u v

/-- After composing with the atlas map the entire image lies in one fibre.
Only that fibre's discreteness, not injectivity, is used. -/
theorem entire_eq_of_discrete_fibres (f : X ⟶ J.obj)
    (hf : ∀ a : J.obj.ratPt, IsDiscrete (f.pt ⁻¹' {a} : Set X.ratPt))
    (p : ℂ → X.ratPt) (hp : ∀ z, HolAt p z) (x y : ℂ) : p x = p y := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt
  have hd : IsDiscrete (range p) := by
    apply (hf (f.pt (p x))).mono
    rintro _ ⟨z,rfl⟩
    exact L.atlas_entire_eq (f.pt ∘ p) (fun w ↦ (f.regAt_pt _).comp (hp w)) z x
  exact ((isPreconnected_range hc).isDiscrete_iff_subsingleton.mp hd)
    (mem_range_self x) (mem_range_self y)

/-- In particular this applies to a finite normalization over the atlas. -/
theorem entire_eq_of_finite (f : X ⟶ J.obj) [IsFinite f.hom]
    (p : ℂ → X.ratPt) (hp : ∀ z, HolAt p z) (x y : ℂ) : p x = p y := by
  apply L.entire_eq_of_discrete_fibres f _ p hp x y
  exact fun a ↦ (Set.finite_coe_iff.mp (f.finite_pointsFiber a)).isDiscrete

/-- For arrows, neither projection need be finite. Both endpoints are
constant by the object result, so the finite *diagonal* suffices. -/
theorem atlas_arrow_entire_eq (p : ℂ → J.arr.ratPt) (hp : ∀ z, HolAt p z) (x y : ℂ) :
    p x = p y := by
  let d := pullback.lift R.s R.t R.over
  have : IsFinite d := R.finite
  have he (f : J.arr ⟶ J.obj) (z : ℂ) : (p z).val.hom ≫ f.hom = (p x).val.hom ≫ f.hom :=
    congrArg (fun a : J.obj.ratPt ↦ a.val.hom)
      (L.atlas_entire_eq (f.pt ∘ p) (fun w ↦ (f.regAt_pt _).comp (hp w)) z x)
  have hf : (d.pt ⁻¹' {d.pt (p x).val} : Set (R.R.pt ℂ)).Finite :=
    Set.finite_coe_iff.mp (d.finite_pointsFiber _)
  have h : (range p).Finite := by
    apply (hf.preimage (f := fun r : J.arr.ratPt ↦ r.val) Subtype.val_injective.injOn).subset
    rintro _ ⟨z,rfl⟩
    change d.pt (p z).val = d.pt (p x).val
    apply Scheme.pt.ext
    change (p z).val.hom ≫ d = (p x).val.hom ≫ d
    apply pullback.hom_ext
    · simpa only [d,Category.assoc,pullback.lift_fst] using he J.src z
    · simpa only [d,Category.assoc,pullback.lift_snd] using he J.tgt z
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp z).continuousAt
  exact ((isPreconnected_range hc).isDiscrete_iff_subsingleton.mp h.isDiscrete)
    (mem_range_self x) (mem_range_self y)

/-- Analytic density suffices; this includes a supplied surjective entire
parametrization of a complex torus. No group law is needed. -/
theorem atlas_eq_of_dense (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p)
    (q : X.ratPt → J.obj.ratPt) (hq : ∀ x, HolAt q x) (x y : X.ratPt) : q x = q y := by
  have h : q = fun _ ↦ q (p 0) := hd.equalizer
    (continuous_iff_continuousAt.mpr fun z ↦ (hq z).continuousAt) continuous_const
    (funext fun z ↦ L.cover.atlas_affine_eq (q ∘ p) (fun w ↦ (hq _).comp (hp w)) z 0)
  exact (congrFun h x).trans (congrFun h y).symm

/-- If the dominated source maps dominantly to the atlas, its target has
at most one complex point, even for a nonreduced presentation. -/
theorem atlas_subsingleton_of_dominant (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z)
    (hd : DenseRange p) (f : X ⟶ J.obj) [hf : IsDominant f.hom] : Subsingleton J.obj.ratPt := by
  have h := f.denseRange_complex_pt (Sp.pt (.id ℂ)) ((isDominant_iff _).mp hf)
  have e : (id : J.obj.ratPt → J.obj.ratPt) = fun _ ↦ f.pt (p 0) :=
    h.equalizer continuous_id continuous_const (funext fun x ↦
      L.atlas_eq_of_dense p hp hd f.pt (fun _ ↦ f.regAt_pt _) x (p 0))
  exact ⟨fun x y ↦ (congrFun e x).trans (congrFun e y).symm⟩

/-- Scheme-theoretic constancy. Reducedness is required of the source, not
of the atlas; analytic points alone would not detect nilpotent directions. -/
theorem atlas_factors_of_dense [AlgebraicGeometry.IsReduced X.X]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) (f : X ⟶ J.obj) :
    ∃ a : J.obj.ratPt, f = X.toBase ≫ J.obj.sectionEquiv a := by
  refine ⟨f.pt (p 0), SFT.Hom.ext_ratPt _ _ fun x ↦ ?_⟩
  rw [SFT.pt_comp, SFT.pt_sectionEquiv]
  exact L.atlas_eq_of_dense p hp hd f.pt (fun _ ↦ f.regAt_pt _) x (p 0)

/-- For an algebraic map, even Zariski density of the entire curve suffices.
The support is taken in the underlying scheme, not its analytic topology. -/
theorem atlas_factors_of_zariski_dense [AlgebraicGeometry.IsReduced X.X]
    (p : ℂ → X.ratPt) (hp : ∀ z, HolAt p z)
    (hd : DenseRange fun z ↦ (p z).val.support) (f : X ⟶ J.obj) :
    ∃ a : J.obj.ratPt, f = X.toBase ≫ J.obj.sectionEquiv a := by
  refine ⟨f.pt (p 0), SFT.Hom.ext_geom_dense p hd fun z ↦ ?_⟩
  rw [SFT.pt_comp, SFT.pt_sectionEquiv]
  exact L.atlas_entire_eq (f.pt ∘ p) (fun w ↦ (f.regAt_pt _).comp (hp w)) z 0

/-- Rigidity in families. Restrict to every complex fibre of the second
projection, then use reducedness to recover equality of morphisms. -/
theorem atlas_family_eq [AlgebraicGeometry.IsReduced (X.prod Y).X]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) (e : X.ratPt)
    (b : X.prod Y ⟶ J.obj) :
    b = SFT.snd X Y ≫ SFT.pair (Y.toBase ≫ X.sectionEquiv e) (𝟙 Y) ≫ b := by
  apply SFT.Hom.ext_ratPt
  intro z
  let y := (SFT.snd X Y).pt z
  let g := SFT.pair (𝟙 X) (X.toBase ≫ Y.sectionEquiv y) ≫ b
  have h := L.atlas_eq_of_dense p hp hd g.pt (fun _ ↦ g.regAt_pt _) ((SFT.fst X Y).pt z) e
  simpa only [g, y, SFT.pt_comp, SFT.pair_pt, SFT.pt_sectionEquiv, SFT.pt_id,
    SFT.pairPt_fst_snd] using h

/-- A unital algebraic action is invisible after mapping to the atlas.
The unit law alone is enough; this applies in particular to group orbits. -/
theorem atlas_orbit_invariant [Smooth X.π] [AlgebraicGeometry.IsReduced Y.X]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) (e : X.ratPt)
    (a : X.prod Y ⟶ Y) (hu : SFT.pair (Y.toBase ≫ X.sectionEquiv e) (𝟙 Y) ≫ a = 𝟙 Y)
    (f : Y ⟶ J.obj) : a ≫ f = SFT.snd X Y ≫ f := by
  let : AlgebraicGeometry.IsReduced (X.prod Y).X := Smooth.isReduced (pullback.snd X.π Y.π)
  rw [L.atlas_family_eq p hp hd e (a ≫ f), ← Category.assoc _ a, hu, Category.id_comp]

/-! ### Arbitrary extensions of the ground field

Spread the map, not the local analytic data. The base at a finite stage is
reduced, separated and of finite type, so family rigidity applies there.
Only the equality of algebraic morphisms is pulled back to the extension.
-/

private theorem stage_factors [Smooth X.π]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p)
    {T : Scheme.{0}} [AlgebraicGeometry.IsReduced T] (u : T ⟶ Sp ℂ) [IsSFT u]
    (b : pullback X.π u ⟶ J.obj.X) (hb : b ≫ J.obj.π = pullback.fst X.π u ≫ X.π) :
    ∃ d : T ⟶ J.obj.X, d ≫ J.obj.π = u ∧ b = pullback.snd X.π u ≫ d := by
  let B : SchFT ℂ := ⟨T,u⟩
  let : AlgebraicGeometry.IsReduced (X.prod B).X := Smooth.isReduced (pullback.snd X.π u)
  let F : X.prod B ⟶ J.obj := ⟨b,hb⟩
  let d := SFT.pair (B.toBase ≫ X.sectionEquiv (p 0)) (𝟙 B) ≫ F
  exact ⟨d.hom, d.over, congrArg SFT.Hom.hom (L.atlas_family_eq p hp hd (p 0) F)⟩

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem spread_factors [Smooth X.π]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p)
    (b : pullback X.π (Sp.map (algebraMap ℂ K)) ⟶ J.obj.X)
    (hb : b ≫ J.obj.π = pullback.fst X.π (Sp.map (algebraMap ℂ K)) ≫ X.π) :
    ∃ d : Sp K ⟶ J.obj.X, d ≫ J.obj.π = Sp.map (algebraMap ℂ K) ∧
      b = pullback.snd X.π (Sp.map (algebraMap ℂ K)) ≫ d := by
  classical
  let B := (RingTower.fg ℂ K).spec
  let g := Whole.CoverSpread.base ℂ K
  have hg : B.Natural (Tower.const _ (Sp ℂ)) g := Whole.CoverSpread.natural ℂ K
  let A := Tower.pb (Tower.cartesian_const X.π).natural hg
  have hf : A.Cartesian B (fun i ↦ pullback.snd X.π (g i)) :=
    Tower.Cartesian.pb_snd hg (Tower.cartesian_const X.π)
  have : A.Good := hf.good_of_qcqs
    (fun i ↦ inferInstanceAs (QuasiCompact (pullback.snd X.π (g i))))
    (fun i ↦ inferInstanceAs (QuasiSeparated (pullback.snd X.π (g i))))
  have ha := (Tower.natural_pb_fst (Tower.cartesian_const X.π).natural hg).comp
    (Tower.cartesian_const X.π).natural
  change A.obj ⊤ ⟶ J.obj.X at b
  have ht : LocallyOfFinitePresentation J.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨i,ne,c,hc,he⟩ := ((Tower.cartesian_const J.obj.π).descends
    (fun _ ↦ ht) ha b hb).exists_stage
  have hu : IsSFT (g i) := by
    lift i to Finset K using ne
    change IsSFT (Sp.map (algebraMap ℂ (Algebra.adjoin ℂ (i : Set K))))
    have : LocallyOfFiniteType (Sp.map (algebraMap ℂ (Algebra.adjoin ℂ (i : Set K)))) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg ℂ K i))
    exact {}
  have : AlgebraicGeometry.IsReduced (B.obj i) := by
    lift i to Finset K using ne
    change AlgebraicGeometry.IsReduced (Sp (Algebra.adjoin ℂ (i : Set K)))
    infer_instance
  obtain ⟨d,h₁,h₂⟩ := L.stage_factors p hp hd (g i) c hc
  have eg : B.map (le_top (a := i)) ≫ g i = g ⊤ := (hg le_top).trans (Category.comp_id _)
  have ec : A.map (le_top (a := i)) ≫ c = b := he.trans (Category.comp_id _)
  refine ⟨B.map le_top ≫ d, ?_, ?_⟩
  · rw [Category.assoc,h₁]; exact eg
  · change b = pullback.snd X.π (g ⊤) ≫ B.map (le_top (a := i)) ≫ d
    rw [← ec, h₂, ← Category.assoc, hf.natural le_top, Category.assoc]

/-- Any model of the base change, not just the chosen pullback. The resulting
point is K-rational, not merely geometric. No embedding of K into ℂ is used. -/
theorem atlas_factors_extension [Smooth X.π]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p)
    {XK YK : SchFT K} (i : SFT.Cart (Sp.map (algebraMap ℂ K)) XK X)
    (j : SFT.Cart (Sp.map (algebraMap ℂ K)) YK J.obj) (f : XK ⟶ YK) :
    ∃ a : YK.ratPt, f = XK.toBase ≫ YK.sectionEquiv a := by
  let u := Sp.map (algebraMap ℂ K)
  let w := (X.cart u).iso i
  let b := (w.hom ≫ f).hom ≫ j.hom
  have hb : b ≫ J.obj.π = pullback.fst X.π u ≫ X.π := by
    unfold b
    rw [Category.assoc, j.over, ← Category.assoc, SFT.Hom.over]
    exact pullback.condition.symm
  obtain ⟨d,h,e⟩ := L.spread_factors p hp hd b hb
  obtain ⟨a,ha,ha'⟩ := j.pb.exists_lift d (𝟙 (Sp K)) (by rw [h,Category.id_comp])
  let t : SFT.base (Sp K) ⟶ YK := ⟨a,ha'⟩
  refine ⟨YK.sectionEquiv.symm t, ?_⟩
  rw [Equiv.apply_symm_apply]
  apply (cancel_epi w.hom).mp
  rw [← Category.assoc, SFT.hom_base (w.hom ≫ XK.toBase)]
  apply j.hom_ext
  rw [SFT.comp_hom _ t, Category.assoc, show t.hom ≫ j.hom = d from ha]
  exact e

/-- Dense one-dimensional entire parametrizations, over the original base. -/
theorem atlas_factors_of_entire [AlgebraicGeometry.IsReduced X.X]
    (p : ℂ → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p) (f : X ⟶ J.obj) :
    ∃ a : J.obj.ratPt, f = X.toBase ≫ J.obj.sectionEquiv a := by
  obtain ⟨q,hq,hs⟩ := CurvePeriod.dense_affine_of_entire p hp hd
  exact L.atlas_factors_of_dense q hq hs f

theorem atlas_A1_factors (f : A1 ℂ ⟶ J.obj) :
    ∃ a : J.obj.ratPt, f = (A1 ℂ).toBase ≫ J.obj.sectionEquiv a := by
  let := Smooth.isReduced (A1 ℂ).π
  obtain ⟨p,hp,hs⟩ := CurvePeriod.a1_entire
  exact L.atlas_factors_of_entire p hp hs.denseRange f

theorem atlas_Gm_factors (f : Gm ℂ ⟶ J.obj) :
    ∃ a : J.obj.ratPt, f = (Gm ℂ).toBase ≫ J.obj.sectionEquiv a := by
  let := Smooth.isReduced (Gm ℂ).π
  obtain ⟨p,hp,hs⟩ := CurvePeriod.gm_entire
  exact L.atlas_factors_of_entire p hp hs.denseRange f

theorem atlas_A1_factors_extension (f : A1 K ⟶ J.obj.baseChange (Sp.map (algebraMap ℂ K))) :
    ∃ a : (J.obj.baseChange (Sp.map (algebraMap ℂ K))).ratPt,
      f = (A1 K).toBase ≫ (J.obj.baseChange (Sp.map (algebraMap ℂ K))).sectionEquiv a := by
  obtain ⟨p,hp,hs⟩ := CurvePeriod.a1_entire
  obtain ⟨q,hq,hd⟩ := CurvePeriod.dense_affine_of_entire p hp hs.denseRange
  exact L.atlas_factors_extension q hq hd (A1.cart _) (J.obj.cart _) f

theorem atlas_Gm_factors_extension (f : Gm K ⟶ J.obj.baseChange (Sp.map (algebraMap ℂ K))) :
    ∃ a : (J.obj.baseChange (Sp.map (algebraMap ℂ K))).ratPt,
      f = (Gm K).toBase ≫ (J.obj.baseChange (Sp.map (algebraMap ℂ K))).sectionEquiv a := by
  obtain ⟨p,hp,hs⟩ := CurvePeriod.gm_entire
  obtain ⟨q,hq,hd⟩ := CurvePeriod.dense_affine_of_entire p hp hs.denseRange
  exact L.atlas_factors_extension q hq hd (Gm.cart _) (J.obj.cart _) f

end RealLocalLift

/-! ### Return to the original presentation over its field of definition

For two possibly incompatible ambient fields, use the residue field of a
point of their fibre product over the field of definition. Only the resulting
equality of maps descends, not a chosen complex point or analytic lift.
-/

section Original
variable {F K E : Type} [Field F] [Field K] [Field E]

private theorem common_field (ρ : F →+* ℂ) (i : F →+* K) :
    ∃ (E : Type) (_ : Field E) (a : ℂ →+* E) (u : K →+* E),
      Sp.map u ≫ Sp.map i = Sp.map a ≫ Sp.map ρ := by
  have : Surjective (Sp.map ρ) := (field_fpqc ρ).2.1
  let T := pullback (Sp.map ρ) (Sp.map i)
  obtain ⟨x,-⟩ := (pullback.snd (Sp.map ρ) (Sp.map i)).surjective (IsLocalRing.closedPoint K)
  let y : (Sp ℂ).pt (T.residueField x) := ⟨T.fromSpecResidueField x ≫ pullback.fst _ _⟩
  let z : (Sp K).pt (T.residueField x) := ⟨T.fromSpecResidueField x ≫ pullback.snd _ _⟩
  have hy : Sp.map y.toRingHom = y.hom := congrArg Scheme.pt.hom (Sp.pt_toRingHom y)
  have hz : Sp.map z.toRingHom = z.hom := congrArg Scheme.pt.hom (Sp.pt_toRingHom z)
  refine ⟨T.residueField x, inferInstance, y.toRingHom, z.toRingHom, ?_⟩
  rw [hz,hy]
  exact (Category.assoc ..).trans ((congrArg (T.fromSpecResidueField x ≫ ·)
    pullback.condition.symm).trans (Category.assoc ..).symm)

/-- Constancy descends by evaluating at the specified section and comparing
with the original map after the faithfully flat extension. -/
private theorem reflect_section {XK : SchFT K} {XE : SchFT E} (u : K →+* E)
    (c : SFT.Cart (Sp.map u) XE XK) (s : SFT.base (Sp K) ⟶ XK)
    (f : XK.X ⟶ R.U) (y : Sp E ⟶ R.U) (hy : c.hom ≫ f = XE.π ≫ y) :
    f = XK.π ≫ s.hom ≫ f := by
  obtain ⟨t,ht,ht'⟩ := c.pb.exists_lift (Sp.map u ≫ s.hom) (𝟙 (Sp E))
    (by rw [Category.assoc, s.over, Category.id_comp]; exact Category.comp_id _)
  have he : Sp.map u ≫ s.hom ≫ f = y := by
    rw [← Category.assoc, ← ht, Category.assoc, hy, ← Category.assoc, ht', Category.id_comp]
  apply Whole.field_base_cancel u c.pb
  rw [hy, ← Category.assoc c.hom, c.over, Category.assoc, he]

namespace RealLocalLift
variable {b : Sp F ⟶ S} {ρ : F →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) R.p)]
    (L : RealLocalLift (RelativeDiagonal.J₀ R (Sp.map ρ ≫ b)))
include L

private theorem original_factors [Smooth X.π]
    (p : Cn n → X.ratPt) (hp : ∀ z, HolAt p z) (hd : DenseRange p)
    (i : F →+* K) (a : ℂ →+* E) (u : K →+* E)
    (eq : Sp.map u ≫ Sp.map i = Sp.map a ≫ Sp.map ρ)
    {XK : SchFT K} {XE : SchFT E} (c : SFT.Cart (Sp.map u) XE XK)
    (d : SFT.Cart (Sp.map a) XE X) (s : SFT.base (Sp K) ⟶ XK)
    (f : XK.X ⟶ R.U) (hf : f ≫ R.p = XK.π ≫ Sp.map i ≫ b) :
    ∃ y : Sp K ⟶ R.U, y ≫ R.p = Sp.map i ≫ b ∧ f = XK.π ≫ y := by
  let : Algebra ℂ E := a.toAlgebra
  let J₀ := RelativeDiagonal.J₀ R (Sp.map ρ ≫ b)
  let j := J₀.obj.cart (Sp.map a)
  let v := RelativeDiagonal.uMap R (Sp.map ρ ≫ b)
  have sq := j.pb.paste_horiz (RelativeDiagonal.obj_isPullback R (Sp.map ρ ≫ b)).flip
  obtain ⟨w,hw,hw'⟩ := sq.exists_lift (c.hom ≫ f) XE.π (by
    rw [Category.assoc, hf, ← Category.assoc, c.over, Category.assoc,
      ← Category.assoc (Sp.map u), eq, Category.assoc])
  let q : XE ⟶ J₀.obj.baseChange (Sp.map a) := ⟨w,hw'⟩
  obtain ⟨z,hz⟩ := L.atlas_factors_extension p hp hd d j q
  refine ⟨s.hom ≫ f, ?_, ?_⟩
  · rw [Category.assoc, hf, ← Category.assoc, s.over]; exact Category.id_comp _
  · let l := (J₀.obj.baseChange (Sp.map a)).sectionEquiv z
    apply reflect_section u c s f (l.hom ≫ j.hom ≫ v)
    change q.hom ≫ j.hom ≫ v = c.hom ≫ f at hw
    rw [← hw, hz, SFT.comp_hom, Category.assoc]
    rfl

/-- The original presentation, over *any* extension of the field whose
chosen complex embedding witnesses Definition 1.2. This is not restricted to
fields containing the complex numbers or embeddable into them. -/
theorem original_A1_factors (i : F →+* K) (f : (A1 K).X ⟶ R.U)
    (hf : f ≫ R.p = (A1 K).π ≫ Sp.map i ≫ b) :
    ∃ y : Sp K ⟶ R.U, y ≫ R.p = Sp.map i ≫ b ∧ f = (A1 K).π ≫ y := by
  obtain ⟨E,hE,a,u,eq⟩ := common_field ρ i
  obtain ⟨p,hp,hs⟩ := CurvePeriod.a1_entire
  obtain ⟨q,hq,hd⟩ := CurvePeriod.dense_affine_of_entire p hp hs.denseRange
  exact L.original_factors q hq hd i a u eq (A1.cart _) (A1.cart _) (A1.sectionOf 0) f hf

/-- The multiplicative group over the same arbitrary extension, evaluated
at its unit section. -/
theorem original_Gm_factors (i : F →+* K) (f : (Gm K).X ⟶ R.U)
    (hf : f ≫ R.p = (Gm K).π ≫ Sp.map i ≫ b) :
    ∃ y : Sp K ⟶ R.U, y ≫ R.p = Sp.map i ≫ b ∧ f = (Gm K).π ≫ y := by
  obtain ⟨E,hE,a,u,eq⟩ := common_field ρ i
  obtain ⟨p,hp,hs⟩ := CurvePeriod.gm_entire
  obtain ⟨q,hq,hd⟩ := CurvePeriod.dense_affine_of_entire p hp hs.denseRange
  exact L.original_factors q hq hd i a u eq (Gm.cart _) (Gm.cart _) (Gm.sectionOf 1) f hf

end RealLocalLift
end Original
end Positive.Active
end

#print axioms Positive.Active.CurvePeriod.dense_affine_of_entire
#print axioms Positive.Active.RealLocalLift.atlas_entire_eq
#print axioms Positive.Active.RealLocalLift.atlas_punctured_eq
#print axioms Positive.Active.RealLocalLift.atlas_Gm_hol_eq
#print axioms Positive.Active.RealLocalLift.entire_eq_of_discrete_fibres
#print axioms Positive.Active.RealLocalLift.entire_eq_of_finite
#print axioms Positive.Active.RealLocalLift.atlas_arrow_entire_eq
#print axioms Positive.Active.RealLocalLift.atlas_eq_of_dense
#print axioms Positive.Active.RealLocalLift.atlas_subsingleton_of_dominant
#print axioms Positive.Active.RealLocalLift.atlas_factors_of_dense
#print axioms Positive.Active.RealLocalLift.atlas_factors_of_zariski_dense
#print axioms Positive.Active.RealLocalLift.atlas_family_eq
#print axioms Positive.Active.RealLocalLift.atlas_orbit_invariant
#print axioms Positive.Active.RealLocalLift.atlas_factors_extension
#print axioms Positive.Active.RealLocalLift.atlas_factors_of_entire
#print axioms Positive.Active.RealLocalLift.atlas_A1_factors
#print axioms Positive.Active.RealLocalLift.atlas_Gm_factors
#print axioms Positive.Active.RealLocalLift.atlas_A1_factors_extension
#print axioms Positive.Active.RealLocalLift.atlas_Gm_factors_extension
#print axioms Positive.Active.RealLocalLift.original_A1_factors
#print axioms Positive.Active.RealLocalLift.original_Gm_factors
