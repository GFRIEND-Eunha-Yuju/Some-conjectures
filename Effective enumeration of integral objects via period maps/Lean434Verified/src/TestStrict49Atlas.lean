import TestStrict46Rigidity
import TestOrbit49Geometry
import TestOrbit49Projective
import WholeModificationBase

/-! # §6. Isolated centres on the original atlas and on finite nodes

The ambient smooth locus has finite complement. On a finite node this remains
true for its inverse image, not in general for the intrinsic smooth locus.
The split is used for density, never as a bound on the singular locus.
The final comparison has a strict action on the new reduced source. It does
not assert that this source is smooth or that the old model has an action.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open TopologicalSpace Set OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.PathGeneration Positive.Resolved Positive.Whole
open Q478.Res Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Positive.TheoremSix.Isolated.Strict49
open Strict46
open Positive.ResolutionFinite OAI.NumberTheory.Vojta.Geometry

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}

/-- The three independent properties on the object scheme. Closedness of
individual points and saturation for the identity action follow below. -/
structure Input (I : ComplexAtlas B) (O : B.U.Opens) : Prop where
  sat : B.s ⁻¹ᵁ O = B.t ⁻¹ᵁ O
  dense : Dense (O : Set B.U)
  finite : (O : Set B.U)ᶜ.Finite

/-- A finite closed subspace here is Jacobson; finiteness alone would
not suffice to make an arbitrary finite T₀ subspace discrete. -/
theorem Input.closed {O : B.U.Opens} (h : Input I O) : ∀ x ∉ O, IsClosed {x} := by
  have : IsSFT I.obj.π := I.objFT
  have : JacobsonSpace B.U := LocallyOfFiniteType.jacobsonSpace I.obj.π
  exact (IsolatedCentre.closed_complement O.isOpen (h.finite.subset (fun _ hx ↦ hx.2))).2

/-- Saturation is on the whole action pullback, not only on closed points. -/
theorem Input.unit_sat {O : B.U.Opens} (h : Input I O) : (trivialAction I).Saturated O := by
  let a := 𝟙 B.U
  change ((trivialAction I).act ≫ a) ⁻¹ᵁ O = (pullback.snd B.t a ≫ a) ⁻¹ᵁ O
  rw [(trivialAction I).source, ← pullback.condition]
  exact congrArg (fun V ↦ (pullback.fst B.t a) ⁻¹ᵁ V) h.sat

/-- In particular no extra quasi-compactness input for the target leg is needed. -/
theorem target_qc (I : ComplexAtlas B) : QuasiCompact B.t := by
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  have : IsLocallyNoetherian B.R := LocallyOfFiniteType.isLocallyNoetherian (B.s ≫ I.obj.π)
  have : CompactSpace B.R := QuasiCompact.compactSpace_of_compactSpace (B.s ≫ I.obj.π)
  have : AlgebraicGeometry.IsNoetherian B.R := {}
  infer_instance

/-- On the actual reduced atlas, including all isolated smooth components.
The Jacobson step extends finiteness from closed to *all* scheme points. -/
theorem original (J : ComplexAtlas R)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    Input J.reduced J.reduced.obj.π.smoothLocus := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := J.reduced_obj_isReduced
  refine ⟨?_, J.reduced.obj.π.dense_smoothLocus_of_perfectField, ?_⟩
  · ext z; exact smooth_invariant J.reduced z
  · have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
    have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
    have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
    have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
    exact (IsolatedCentre.closed_complement J.reduced.obj.π.smoothLocus.isOpen
      (finite_singular_of_dim_le_zero J.reduced.obj.π dim)).1

/-- Étale restriction of the intrinsic smooth locus to the positive summand. -/
theorem positive_open (S : Split I) :
    S.e.hom ⁻¹ᵁ I.obj.π.smoothLocus = S.complex.obj.π.smoothLocus := by
  ext z
  change S.e.hom z ∈ I.obj.π.smoothLocus ↔ z ∈ S.X.π.smoothLocus
  rw [smooth_at_image, S.e.over, Scheme.Hom.mem_smoothLocus]
  exact ⟨fun h ↦ h.formal, fun h ↦ ⟨S.X.π.fpAt _,h⟩⟩

/-- For a split of the original reduction this is precisely the open
on which *any* intrinsic model is an isomorphism. -/
theorem original_positive (J : ComplexAtlas R)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (S : Split J.reduced) (M : Intrinsic S.complex) : Input S.complex M.A.U := by
  refine ⟨?_, ?_, ?_⟩
  · rw [M.regular]; ext z; exact smooth_invariant S.complex z
  · have h := M.A.dense; rwa [DenseRange, M.A.U.range_ι] at h
  · rw [M.regular, ← positive_open S]
    exact S.e.hom.finite_preimage (original J dim).finite

/-- The original open works for the glued projective modification; no
choice of a smaller principal open or omission of isolated points. -/
theorem original_model (J : ComplexAtlas R)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (S : Split J.reduced) (M : Intrinsic S.complex) :
    Input J.reduced J.reduced.obj.π.smoothLocus ∧ IsProjective (entire S M.A.q) ∧
      IsIso (entire S M.A.q ∣_ J.reduced.obj.π.smoothLocus) := by
  have := J.reduced_obj_isReduced
  have G := geometry S M
  exact ⟨original J dim, G.proj, G.iso⟩

/-- Add *all* zero-dimensional components back. A nonempty test open
missing them is tested on the positive part, via its actual inclusion. -/
theorem add_zero (S : Split I) {V : B.U.Opens} (sat : B.s ⁻¹ᵁ V = B.t ⁻¹ᵁ V)
    (fin : (V : Set B.U)ᶜ.Finite) (den : Dense (S.e.hom ⁻¹' (V : Set B.U))) :
    Input I (S.zero ⊔ V) := by
  refine ⟨?_, dense_iff_inter_open.mpr ?_, fin.subset (fun _ hx hv ↦ hx (.inr hv))⟩
  · ext z
    exact or_congr (SetLike.ext_iff.mp S.satZero z) (SetLike.ext_iff.mp sat z)
  · rintro W hw ⟨x,hx⟩
    by_cases h : x ∈ S.zero
    · exact ⟨x,hx,.inl h⟩
    obtain ⟨z,rfl⟩ : x ∈ range S.e.hom := by rw [S.positive]; exact h
    obtain ⟨y,hy,hv⟩ := den.inter_open_nonempty _ (hw.preimage S.e.hom.continuous) ⟨z,hx⟩
    exact ⟨S.e.hom y,hy,.inr hv⟩

/-- The ambient-good open on a finite reduced node, with the identity
summand restored. This construction is prior to any choice of resolution. -/
theorem finite_node [AlgebraicGeometry.IsReduced I.obj.X]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) (S : Split I) :
    ∃ g : I.obj ⟶ J.reduced.obj, IsFinite g.hom ∧ g ≫ J.reductionObj = f ∧
      Input S.complex ((S.inc ≫ g).hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) ∧
      Input I (S.zero ⊔ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) := by
  obtain ⟨g,hg,fac,_⟩ := factor_finite (I := I) (J := J) f
  have : IsFinite (S.inc ≫ g).hom := inferInstanceAs (IsFinite (S.e.hom ≫ g.hom))
  let V := g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  have fin : (V : Set B.U)ᶜ.Finite := g.hom.finite_preimage (original J dim).finite
  have den := S.positive_dense (J := J) (S.inc ≫ g) dim
  have sat : B.s ⁻¹ᵁ V = B.t ⁻¹ᵁ V := by
    have : AlgebraicGeometry.IsReduced B.R := Smooth.isReduced B.s
    obtain ⟨k,hk⟩ := AtlasReduction.exists_lift l
    have eq : g.hom ≫ AtlasReduction.ι R.U = f.hom := congrArg SFT.Hom.hom fac
    have u : k ≫ AtlasReduction.redMap R.s = B.s ≫ g.hom := by
      rw [← cancel_mono (AtlasReduction.ι R.U), Category.assoc, AtlasReduction.redMap_ι,
        ← Category.assoc, hk, Category.assoc, eq, hu]
    have v : k ≫ AtlasReduction.redMap R.t = B.t ≫ g.hom := by
      rw [← cancel_mono (AtlasReduction.ι R.U), Category.assoc, AtlasReduction.redMap_ι,
        ← Category.assoc, hk, Category.assoc, eq, hv]
    change (B.s ≫ g.hom) ⁻¹ᵁ J.reduced.obj.π.smoothLocus =
      (B.t ≫ g.hom) ⁻¹ᵁ J.reduced.obj.π.smoothLocus
    rw [← u, ← v]
    exact congrArg (fun W ↦ k ⁻¹ᵁ W) (original J dim).sat
  refine ⟨g,hg,fac,⟨?_,den,S.e.hom.finite_preimage fin⟩,add_zero S sat fin den⟩
  have us := (RestrictedAtlas.source_isPullback I S.e S.sat).w
  have ut := (RestrictedAtlas.target I S.e S.sat).w
  change (S.atlas.s ≫ S.e.hom) ⁻¹ᵁ V = (S.atlas.t ≫ S.e.hom) ⁻¹ᵁ V
  rw [← us, ← ut]
  exact congrArg (fun W ↦ S.arrow ⁻¹ᵁ W) sat

section Comparison
variable {Y : Scheme.{0}} {O : B.U.Opens}

/-- A new strict modification together with its actual comparison to the
specified model. The image clause allows vertical components in that model. -/
structure Refinement (I : ComplexAtlas B) (O : B.U.Opens) (p : Y ⟶ B.U) where
  input : Input I O
  K : B.U.IdealSheafData
  away : ∀ x ∈ O, x ∉ K.support
  stable : (trivialAction I).StableCentre K
  proj : IsProjective K.π
  iso : IsIso (K.π ∣_ O)
  red : AlgebraicGeometry.IsReduced K.blowup
  dense : Dense (K.π ⁻¹' (O : Set B.U))
  surj : Surjective K.π
  D : AtlasAction B K.π (K.π ≫ I.obj.π)
  both : Both D
  equiv : D.Equivariant (trivialAction I) K.π
  r : K.blowup ⟶ Y
  comm : r ≫ p = K.π
  unique : ∀ u : K.blowup ⟶ Y, u ≫ p = K.π → u = r
  projective : IsProjective r
  image : range r = closure (p ⁻¹' (O : Set B.U))

/-- Saturation upstairs, on the same action that gives both pullbacks. -/
theorem Refinement.saturated {p : Y ⟶ B.U} (E : Refinement I O p) :
    E.D.Saturated (E.K.π ⁻¹ᵁ O) := by
  change (E.D.act ≫ E.K.π) ⁻¹ᵁ O = (pullback.snd B.t E.K.π ≫ E.K.π) ⁻¹ᵁ O
  rw [E.D.source, ← pullback.condition]
  exact congrArg (fun V ↦ (pullback.fst B.t E.K.π) ⁻¹ᵁ V) E.input.sat

/-- The groupoid and base equality are needed only by orbit symmetrisation,
not by the finite-complement and density lemmas above. -/
theorem Input.dominate [GroupoidLaws B] [IsAffine B.U] [AlgebraicGeometry.IsReduced I.obj.X]
    (h : Input I O) (hb : I.base = B.p) (p : Y ⟶ B.U) [IsProjective p] [IsIso (p ∣_ O)] :
    Nonempty (Refinement I O p) := by
  have : IsSFT I.obj.π := I.objFT
  have := target_qc I
  have := LocallyOfFiniteType.isLocallyNoetherian I.obj.π
  have : AlgebraicGeometry.IsNoetherian B.U := {}
  have e : 𝟙 B.U ≫ B.p = I.obj.π ≫ 𝟙 (Sp ℂ) := by
    rw [Category.id_comp, Category.comp_id]; exact hb.symm
  obtain ⟨K,away,stable,proj,iso,⟨r,comm,uniq⟩,act⟩ :=
    IsolatedCentre.dominate_projective_of_closed (trivialAction I) (𝟙 _) e
      h.unit_sat h.dense h.finite h.closed p
  rw [Category.comp_id] at act
  obtain ⟨D,eq⟩ := act
  obtain ⟨red,den,sur⟩ := IsolatedCentre.source_geometry h.dense K
  obtain ⟨pr,im,_⟩ := IsolatedCentre.comparison_image den r comm
  exact ⟨⟨h,K,away,stable,proj,iso,red,den,sur,D,D.source_cartesian,eq,r,comm,uniq,pr,im⟩⟩

/-- The comparison to a genuine glued intrinsic resolution hits every point.
Density on this target is supplied by `Geometry.dense_upstairs`. -/
theorem original_refinement [GroupoidLaws R] [IsAffine R.U] (J : ComplexAtlas R)
    (hb : J.base = R.p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (S : Split J.reduced) (M : Intrinsic S.complex) :
    ∃ E : Refinement J.reduced J.reduced.obj.π.smoothLocus (entire S M.A.q), Surjective E.r := by
  have := AtlasReduction.groupoid R
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have := J.reduced_obj_isReduced
  have hb' : J.reduced.base = (AtlasReduction.atlas R).p :=
    congrArg (fun π ↦ AtlasReduction.ι R.U ≫ π) hb
  have G := geometry S M
  have := G.proj
  have := G.iso
  obtain ⟨E⟩ := (original J dim).dominate hb' (entire S M.A.q)
  refine ⟨E,⟨fun y ↦ ?_⟩⟩
  change y ∈ range E.r
  rw [E.image]; exact G.dense_upstairs y

/-- Neither a split nor a model has to be supplied by the caller. -/
theorem original_exists [GroupoidLaws R] [IsAffine R.U] (J : ComplexAtlas R)
    (hb : J.base = R.p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    ∃ (S : Split J.reduced) (M : Intrinsic S.complex)
      (E : Refinement J.reduced J.reduced.obj.π.smoothLocus (entire S M.A.q)), Surjective E.r := by
  obtain ⟨S⟩ := split_exists J.reduced
  have := J.reduced_obj_isReduced
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsAffine S.atlas.U := isAffine_of_isAffineHom S.e.hom
  have : AlgebraicGeometry.IsReduced S.complex.obj.X := Smooth.isReduced S.e.hom
  obtain ⟨_,_,N,q,hq,_⟩ := intrinsic_resolution S.complex
  exact ⟨S,ofModel hq,original_refinement J hb dim S (ofModel hq)⟩
end Comparison

/-- Glue the identity after base change. No density requirement is imposed
on the raw pullback: it can contain vertical components. -/
theorem pullback_model (S : Split I) (g : I.obj ⟶ J.reduced.obj) {Y : Scheme.{0}}
    (p : Y ⟶ J.reduced.obj.X) [IsProjective p] [IsIso (p ∣_ J.reduced.obj.π.smoothLocus)] :
    let a := pullback.snd p (S.inc ≫ g).hom
    IsProjective (entire S a) ∧ IsIso (entire S a ∣_ (S.zero ⊔ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus)) := by
  let V := g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  let a := pullback.snd p (S.inc ≫ g).hom
  have : IsProjective a := by unfold a; infer_instance
  have hi := modification_isIso_baseChange (O := J.reduced.obj.π.smoothLocus)
    (IsPullback.of_hasPullback p (S.inc ≫ g).hom) (by infer_instance)
  have : IsIso (a ∣_ S.e.hom ⁻¹ᵁ V) := hi
  have := IsProjective.of_isClosedImmersion S.e.hom
  have := IsProjective.comp a S.e.hom
  have := IsClosedImmersion.of_isPreimmersion S.zero.ι (by rw [S.zero.range_ι]; exact S.closed)
  have := IsProjective.of_isClosedImmersion S.zero.ι
  refine ⟨projective_sum _ S.zero.ι, isIso_restrict_iff.mpr ?_⟩
  have sq := (sectionOver_cartesian a (S.e.hom ⁻¹ᵁ V)).paste_horiz (positive_square S a)
  have pos := (isIso_iff_range_subset_isoLocus sq).mp (by infer_instance)
  have zero := (isIso_iff_range_subset_isoLocus (zero_square S a)).mp (by infer_instance)
  intro x hx
  by_cases h : x ∈ S.zero
  · apply zero; rw [S.zero.range_ι]; exact h
  have hv : x ∈ V := Or.resolve_left hx h
  obtain ⟨z,rfl⟩ : x ∈ range S.e.hom := by rw [S.positive]; exact h
  exact pos ⟨⟨z,hv⟩,rfl⟩

/-- At a finite node refine the pullback of the original model, *not* the
intrinsic resolution of an arbitrary singular node. The image of `E.r` is
exactly the closure of the good inverse image by `E.image`. -/
theorem node_refinement [GroupoidLaws B] [IsAffine R.U] [AlgebraicGeometry.IsReduced I.obj.X]
    (hb : I.base = B.p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) (S : Split I)
    (T : Split J.reduced) (M : Intrinsic T.complex) :
    ∃ g : I.obj ⟶ J.reduced.obj, IsFinite g.hom ∧ g ≫ J.reductionObj = f ∧
      Nonempty (Refinement I (S.zero ⊔ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus)
        (entire S (pullback.snd (entire T M.A.q) (S.inc ≫ g).hom))) := by
  have : IsAffine B.U := isAffine_of_isAffineHom f.hom
  obtain ⟨g,fg,fac,_,h⟩ := finite_node dim f l hu hv S
  obtain ⟨_,pr,iso⟩ := original_model J dim T M
  obtain ⟨pa,ia⟩ := pullback_model (J := J) S g (entire T M.A.q)
  exact ⟨g,fg,fac,h.dominate hb (entire S (pullback.snd (entire T M.A.q) (S.inc ≫ g).hom))⟩

section GivenPart
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
  {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
  {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
  (A : Part I J f hp)

/-- Use the *specified* reduction factor of the existing Part. Its smaller
open gives density, but finiteness is required only for the ambient open. -/
theorem part_input
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (l : B.R ⟶ R.R) (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) :
    Input I (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) := by
  have := A.finite
  have hd := A.dense
  rw [DenseRange,A.U.range_ι,A.good] at hd
  refine ⟨?_,hd.mono (fun _ hx ↦ hx.2),A.g.hom.finite_preimage (original J dim).finite⟩
  obtain ⟨k,_,u,v⟩ := A.reduced_arrow l hu hv
  change (B.s ≫ A.g.hom) ⁻¹ᵁ J.reduced.obj.π.smoothLocus =
    (B.t ≫ A.g.hom) ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  rw [← u,← v]
  exact congrArg (fun W ↦ k ⁻¹ᵁ W) (original J dim).sat

/-- The new strict source and the given Part have a common resolution over
exactly `A.U`. Even their maps to the raw pullback agree there and on the
whole common resolution. No action on this common resolution is assumed. -/
theorem part_refinement [GroupoidLaws B] [IsAffine R.U] [AlgebraicGeometry.IsReduced I.obj.X]
    (hb : I.base = B.p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (l : B.R ⟶ R.R) (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom) :
    ∃ (E : Refinement I (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus) (pullback.snd p A.g.hom))
      (j : A.U.toScheme ⟶ E.K.blowup) (M : Resolution.Model (A.U.ι ≫ I.obj.π))
      (a : M.Y ⟶ A.N.Y) (b : M.Y ⟶ E.K.blowup),
      E.D.Saturated (E.K.π ⁻¹ᵁ A.U) ∧ Common A.U.ι I.obj.π A.q E.K.π A.N.j j M a b ∧
      a ≫ pullback.lift A.b A.q A.comm = b ≫ E.r ∧ range (pullback.lift A.b A.q A.comm) = range E.r := by
  have := A.finite
  have : IsAffine J.reduced.obj.X := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsAffine B.U := isAffine_of_isAffineHom A.g.hom
  have : IsSFT I.obj.π := I.objFT
  have := LocallyOfFiniteType.isLocallyNoetherian I.obj.π
  have : AlgebraicGeometry.IsNoetherian B.U := {}
  have : IsQuasiProjective I.obj.π := IsQuasiProjective.of_affine _
  let V := A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  let m := pullback.snd p A.g.hom
  have := hp.projective
  have : IsProjective m := by unfold m; infer_instance
  have ip : IsIso (p ∣_ J.reduced.obj.π.smoothLocus) := by
    have w := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    apply isIso_restrict_iff.mpr
    intro x hx
    exact w ⟨⟨x,hx⟩,rfl⟩
  have im : IsIso (m ∣_ V) := modification_isIso_baseChange (IsPullback.of_hasPullback p A.g.hom) ip
  obtain ⟨E⟩ := (part_input A dim l hu hv).dominate hb m
  have sub : A.U ≤ V := by rw [A.good]; exact inf_le_right
  have := E.proj
  have := E.K.isBlowup_π.isIso_restrict A.U (fun x hx ↦ E.away x (sub hx))
  have hd := A.dense
  rw [DenseRange,A.U.range_ι] at hd
  obtain ⟨_,den,_⟩ := IsolatedCentre.source_geometry hd E.K
  have hs : Smooth (A.U.ι ≫ I.obj.π) := by rw [← A.N.over]; infer_instance
  have := A.resolves.projective
  obtain ⟨M,a,b,c⟩ := common_resolution A.U.ι I.obj.π hs A.dense A.q E.K.π A.N.j
    (sectionOver E.K.π A.U) A.resolves.isPullback (sectionOver_cartesian E.K.π A.U)
    A.N.dense (by rw [DenseRange,IsolatedCentre.range_section]; exact den)
  let w := pullback.lift A.b A.q A.comm
  have left : (a ≫ w) ≫ m = a ≫ A.q := by rw [Category.assoc]; exact congrArg (a ≫ ·) (pullback.lift_snd ..)
  have right : (b ≫ E.r) ≫ m = a ≫ A.q := by rw [Category.assoc,E.comm,c.comm]
  have eq : a ≫ w = b ≫ E.r := by
    have := Smooth.isReduced M.π
    have : IsDominant M.j := ⟨M.dense⟩
    have := IsProjective.isProper m
    have : IsIso (m ∣_ A.U) := isIso_restrict_iff.mpr (sub.trans (isIso_restrict_iff.mp im))
    apply ext_of_isDominant_of_isSeparated m (left.trans right.symm) M.j
    apply unique_over_open (sectionOver_cartesian m A.U) (i := 𝟙 _)
    · rw [Category.assoc M.j (a ≫ w),left,c.base.comm,Category.id_comp]
    · rw [Category.assoc M.j (b ≫ E.r),right,c.base.comm,Category.id_comp]
  refine ⟨E,_,M,a,b,?_,c,eq,?_⟩
  · change (E.D.act ≫ E.K.π) ⁻¹ᵁ A.U = (pullback.snd B.t E.K.π ≫ E.K.π) ⁻¹ᵁ A.U
    rw [E.D.source,← pullback.condition]
    exact congrArg (fun W ↦ (pullback.fst B.t E.K.π) ⁻¹ᵁ W) (A.saturated l hu hv)
  · have := c.onto_left
    have := c.onto_right
    have k : range (w ∘ a) = range (E.r ∘ b) := congrArg (fun u ↦ range (u : M.Y ⟶ _)) eq
    rwa [range_comp,range_comp,a.surjective.range_eq,b.surjective.range_eq,image_univ,image_univ] at k
end GivenPart

#print axioms Input.closed
#print axioms Input.unit_sat
#print axioms target_qc
#print axioms original
#print axioms original_positive
#print axioms original_model
#print axioms finite_node
#print axioms Refinement.saturated
#print axioms Input.dominate
#print axioms original_refinement
#print axioms original_exists
#print axioms pullback_model
#print axioms node_refinement
#print axioms part_input
#print axioms part_refinement
end Positive.TheoremSix.Isolated.Strict49
