import CechAtlas
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic

/-! # Simultaneous finite étale shrinking of the endpoints of a groupoid

Use the integral part of the Zariski main factorization to remove the boundary,
then take the complement of the closure of the orbit of the bad set. This
retains the generic points of all irreducible components.
-/

noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Bridge434.Cech OAI.NumberTheory.Transcendence.Spectral
namespace Positive.Active.FiniteShrink
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1700
set_option backward.isDefEq.respectTransparency false

variable {X Y S : Scheme.{u}}

private theorem integral_eq {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.IsIntegral) {p q : PrimeSpectrum B} (h : p ⤳ q)
    (he : p.comap φ = q.comap φ) : p = q := by
  let := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hφ⟩
  have hp : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes p q).mpr h
  apply PrimeSpectrum.ext
  by_contra hne
  exact (Ideal.IsIntegral.under_lt_under (R := A) (hp.lt_of_ne hne)).ne
    (congrArg PrimeSpectrum.asIdeal he)

/-- Incomparability for integral morphisms, including non-finite normalizations. -/
theorem isMax_of_integral (g : X ⟶ Y) [IsIntegralHom g] {x : X}
    (hx : IsMax (g x)) : IsMax x := by
  intro y hy
  have hgy := Specializes.map hy g.continuous
  have he : g y = g x := (hgy.antisymm (hx hgy)).eq
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (mem_univ (g x)) isOpen_univ
  have hV := hU.preimage g
  have hyU : y ∈ g ⁻¹ᵁ U := show g y ∈ U from he.symm ▸ hxU
  change x ∈ g ⁻¹ᵁ U at hxU
  have hs : (⟨y, hyU⟩ : g ⁻¹ᵁ U) ⤳ ⟨x, hxU⟩ := (subtype_specializes_iff _ _).mpr hy
  have e : hV.primeIdealOf ⟨y, hyU⟩ = hV.primeIdealOf ⟨x, hxU⟩ := by
    refine integral_eq (g.app U).hom (g.isIntegral_app U hU) ?_ ?_
    · exact hs.map hV.isoSpec.hom.continuous
    rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.comap_primeIdealOf_appLE U hU,
      IsAffineOpen.comap_primeIdealOf_appLE U hU]
    exact congrArg hU.primeIdealOf (Subtype.ext he)
  have ey : y = x := by simpa only [hV.fromSpec_primeIdealOf] using congrArg hV.fromSpec e
  exact ey.le

private theorem etale_lqf (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f := by
  refine (f.quasiFiniteLocus_eq_top_iff).mp (top_le_iff.mp fun x _ ↦ ?_)
  have h := f.etaleAt x
  let := (f.mapOs x).toAlgebra
  have : Algebra.FormallyUnramified (Y.Os (f x)) (X.Os x) := h.formal.formallyUnramified
  have : Algebra.EssFiniteType (Y.Os (f x)) (X.Os x) := h.fpAt.essFiniteType
  exact inferInstanceAs (Algebra.QuasiFinite (Y.Os (f x)) (X.Os x))

section ZMT
variable (f : X ⟶ Y) [QuasiCompact f] [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyQuasiFinite f]

/-- Remove the image of the boundary of the Zariski main open immersion. -/
def finiteOpen : Y.Opens :=
  ⟨(f.fromNormalization '' (range f.toNormalization)ᶜ)ᶜ,
    (f.fromNormalization.isClosedMap _
      f.toNormalization.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩

/-- Finiteness persists on every smaller open. No finiteness of the full
normalization is needed. -/
theorem finite_on {V : Y.Opens} (hV : V ≤ finiteOpen f) : IsFinite (f ∣_ V) := by
  have hi : IsIso (f.toNormalization ∣_ f.fromNormalization ⁻¹ᵁ V) := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ?_⟩
    rw [surjective_iff]
    intro y
    have hy : y.val ∈ range f.toNormalization := by
      by_contra h
      exact hV (show f.fromNormalization y.val ∈ V from y.property) ⟨y.val, h, rfl⟩
    obtain ⟨x, hx⟩ := hy
    have h : f.toNormalization x ∈ f.fromNormalization ⁻¹ᵁ V := hx.symm ▸ y.property
    exact ⟨⟨x, h⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hx)⟩
  refine (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨?_, inferInstance⟩
  rw [← f.toNormalization_fromNormalization, morphismRestrict_comp]
  infer_instance

theorem mem_finiteOpen [CompactSpace Y] [QuasiSeparatedSpace Y] {y : Y} (hy : IsMax y) :
    y ∈ finiteOpen f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  have := QuasiCompact.compactSpace_of_compactSpace f.fromNormalization
  have := quasiSeparatedSpace_of_quasiSeparated f.fromNormalization
  have : SpectralSpace X := ⟨⟩
  have : SpectralSpace f.normalization := ⟨⟩
  rintro ⟨z, hz, rfl⟩
  have hm := isMax_of_integral f.fromNormalization hy
  obtain ⟨w, hw, hs⟩ := (isPatchClosed_range f.toNormalization.isSpectralMap).mem_closure_iff.mp
    (f.toNormalization.denseRange z)
  exact hz ((hs.antisymm (hm hs)).eq ▸ hw)

/-- A separated quasi-finite morphism of finite type is finite over a dense
open, with no reducedness, Noetherian or irreducibility assumption. -/
theorem dense_finiteOpen [CompactSpace Y] [QuasiSeparatedSpace Y] :
    Dense (finiteOpen f : Set Y) := by
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Y))).mono
  exact fun _ hy ↦ mem_finiteOpen f (Scheme.isMax_iff_generic.mpr hy)

end ZMT

section Saturation
variable (D : Atlas S)

/-- The orbit of a set of points, allowing arbitrary residue fields. -/
def orbit (F : Set D.U) : Set D.U := D.t '' (D.s ⁻¹' F)

theorem subset_orbit (F : Set D.U) : F ⊆ orbit D F := by
  intro x hx
  refine ⟨D.unit x, ?_, ?_⟩
  · change D.s (D.unit x) ∈ F
    rwa [← Scheme.Hom.comp_apply, D.unit_s]
  · rw [← Scheme.Hom.comp_apply, D.unit_t]
    rfl

theorem orbit_saturated (F : Set D.U) : D.s ⁻¹' orbit D F = D.t ⁻¹' orbit D F := by
  have forward (r : D.R) (h : D.s r ∈ orbit D F) : D.t r ∈ orbit D F := by
    obtain ⟨q, hq, eq⟩ := h
    obtain ⟨z, hl, hr⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.t) (g := D.s) q r eq
    refine ⟨D.mul z, ?_, ?_⟩
    · change D.s (D.mul z) ∈ F
      rw [← Scheme.Hom.comp_apply, D.mul_s, Scheme.Hom.comp_apply, hl]
      exact hq
    · rw [← Scheme.Hom.comp_apply, D.mul_t, Scheme.Hom.comp_apply, hr]
  ext r
  refine ⟨forward r, fun h ↦ ?_⟩
  have hi := forward (D.inv r)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.inv_s, D.inv_t] at hi
  exact hi h

/-- Largest saturated open inside `W`. -/
def core (W : D.U.Opens) : D.U.Opens :=
  ⟨(closure (orbit D (W : Set D.U)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩

theorem core_le (W : D.U.Opens) : core D W ≤ W := by
  intro x hx
  by_contra h
  exact hx (subset_closure (subset_orbit D (W : Set D.U)ᶜ h))

theorem core_saturated (W : D.U.Opens) : D.s ⁻¹ᵁ core D W = D.t ⁻¹ᵁ core D W := by
  apply SetLike.coe_injective
  change D.s ⁻¹' (closure (orbit D (W : Set D.U)ᶜ))ᶜ = D.t ⁻¹' (closure (orbit D (W : Set D.U)ᶜ))ᶜ
  rw [preimage_compl, preimage_compl,
    D.s.isOpenMap.preimage_closure_eq_closure_preimage D.s.continuous,
    D.t.isOpenMap.preimage_closure_eq_closure_preimage D.t.continuous, orbit_saturated]

theorem le_core {V W : D.U.Opens} (hle : V ≤ W) (hsat : D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V) :
    V ≤ core D W := by
  have h : orbit D (W : Set D.U)ᶜ ⊆ (V : Set D.U)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ ht
    have hmem : r ∈ D.t ⁻¹ᵁ V := ht
    rw [← hsat] at hmem
    exact hr (hle hmem)
  exact fun _ hx hc ↦ closure_minimal h V.isOpen.isClosed_compl hc hx

/-- Generizations lift along the source. A point of the target over a generic
point is itself generic on the arrow scheme by quasi-finiteness. -/
theorem generic_source {r : D.R} (ht : IsMax (D.t r)) : IsMax (D.s r) := by
  have := etale_lqf D.t
  have hr := D.t.strictMono_of_locallyQuasiFinite.isMax_of_apply ht
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Flat.generalizingMap D.s hy
  exact Specializes.map (hr hz) D.s.continuous

variable [CompactSpace D.U] [QuasiSeparatedSpace D.U]

/-- The orbit of a closed set is patch closed. Its closure cannot acquire
a generic point unless the original closed set already contained one. -/
theorem mem_core [QuasiCompact D.t] [QuasiSeparated D.t] {W : D.U.Opens}
    (hW : ∀ x : D.U, IsMax x → x ∈ W) {y : D.U} (hy : IsMax y) : y ∈ core D W := by
  have := QuasiCompact.compactSpace_of_compactSpace D.t
  have := quasiSeparatedSpace_of_quasiSeparated D.t
  have : SpectralSpace D.U := ⟨⟩
  have : SpectralSpace D.R := ⟨⟩
  have hc : IsPatchClosed (orbit D (W : Set D.U)ᶜ) :=
    (isPatchClosed_of_isClosed (W.isOpen.isClosed_compl.preimage D.s.continuous)).image
      D.t.isSpectralMap
  intro h
  obtain ⟨_, ⟨r, hr, rfl⟩, hs⟩ := hc.mem_closure_iff.mp h
  have he : D.t r = y := (hs.antisymm (hy hs)).eq
  exact hr (hW _ (generic_source D (he.symm ▸ hy)))

/-- Shrink inside any prescribed neighbourhood of all generic points. -/
theorem exists_dense_saturated_finite_le [QuasiCompact D.s] [QuasiCompact D.t]
    [IsSeparated D.s] [IsSeparated D.t] (W : D.U.Opens) (hW : ∀ x : D.U, IsMax x → x ∈ W) :
    ∃ V : D.U.Opens, V ≤ W ∧ (∀ x : D.U, IsMax x → x ∈ V) ∧ Dense (V : Set D.U) ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  have := etale_lqf D.s
  have := etale_lqf D.t
  let B := W ⊓ finiteOpen D.s ⊓ finiteOpen D.t
  have hB : ∀ x : D.U, IsMax x → x ∈ B := fun x hx ↦
    ⟨⟨hW x hx, mem_finiteOpen D.s hx⟩, mem_finiteOpen D.t hx⟩
  have hV : ∀ x : D.U, IsMax x → x ∈ core D B := fun _ hx ↦ mem_core D hB hx
  have hl := core_le D B
  refine ⟨core D B, hl.trans (inf_le_left.trans inf_le_left), hV, ?_, core_saturated D B,
    finite_on D.s (hl.trans (inf_le_left.trans inf_le_right)), finite_on D.t (hl.trans inf_le_right)⟩
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := D.U))).mono
  exact fun x hx ↦ hV x (Scheme.isMax_iff_generic.mpr hx)

/-- Quasi-compact separated endpoints suffice, with no groupoid laws beyond
the endpoint identities built into `Atlas`. -/
theorem exists_dense_saturated_finite [QuasiCompact D.s] [QuasiCompact D.t]
    [IsSeparated D.s] [IsSeparated D.t] :
    ∃ V : D.U.Opens, Dense (V : Set D.U) ∧ D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧
      IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  obtain ⟨V, _, _, hd, hs, h₁, h₂⟩ := exists_dense_saturated_finite_le D ⊤ (fun _ _ ↦ trivial)
  exact ⟨V, hd, hs, h₁, h₂⟩

/-- The finite diagonal makes both endpoints composites of a finite morphism
and a base change of the structure map. -/
theorem exists_of_finite_diagonal [QuasiCompact D.p] [IsSeparated D.p] :
    ∃ V : D.U.Opens, Dense (V : Set D.U) ∧ D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧
      IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  have hs : IsSeparated D.s := by rw [← pullback.lift_fst D.s D.t D.over]; infer_instance
  have ht : IsSeparated D.t := by rw [← pullback.lift_snd D.s D.t D.over]; infer_instance
  have qs : QuasiCompact D.s := by rw [← pullback.lift_fst D.s D.t D.over]; infer_instance
  have qt : QuasiCompact D.t := by rw [← pullback.lift_snd D.s D.t D.over]; infer_instance
  exact exists_dense_saturated_finite D

end Saturation

/-- The affine groupoid case. -/
theorem exists_affine (D : Atlas S) [IsAffine D.U] [IsAffine D.R] [Nonempty D.U] :
    ∃ V : D.U.Opens, (V : Set D.U).Nonempty ∧ Dense (V : Set D.U) ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  obtain ⟨V, hd, hs, h₁, h₂⟩ := exists_dense_saturated_finite D
  exact ⟨V, hd.nonempty, hd, hs, h₁, h₂⟩

/-- For an affine object scheme over a quasi-separated base, the supplied
finite diagonal alone controls the arrow scheme. -/
theorem exists_affine_over_qs (D : Atlas S) [IsAffine D.U] [QuasiSeparatedSpace S]
    [Nonempty D.U] :
    ∃ V : D.U.Opens, (V : Set D.U).Nonempty ∧ Dense (V : Set D.U) ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  obtain ⟨V, hd, hs, h₁, h₂⟩ := exists_of_finite_diagonal D
  exact ⟨V, hd.nonempty, hd, hs, h₁, h₂⟩

/-- Saturation in the range form used for restriction along an open immersion. -/
theorem saturated_range {D : Atlas S} {V : D.U.Opens} (h : D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V) :
    D.s ⁻¹' range V.ι = D.t ⁻¹' range V.ι := by
  rw [V.range_ι]
  exact congrArg (fun O : D.R.Opens ↦ (O : Set D.R)) h

/-- Transfer finiteness to a pullback along any morphism landing in `V`. -/
theorem finite_of_square {R U : Scheme.{u}} {f : X ⟶ Y} {V : Y.Opens}
    (hf : IsFinite (f ∣_ V)) {i : U ⟶ Y} (hi : range i ⊆ (V : Set Y))
    {a : R ⟶ X} {g : R ⟶ U} (sq : IsPullback a g f i) : IsFinite g := by
  let j := IsOpenImmersion.lift V.ι i (by rw [V.range_ι]; exact hi)
  have hj : j ≫ V.ι = i := IsOpenImmersion.lift_fac ..
  have pr := (isPullback_morphismRestrict f V).flip
  let b := pr.lift a (g ≫ j) (by rw [Category.assoc, hj, sq.w])
  have hba : b ≫ (f ⁻¹ᵁ V).ι = a := pr.lift_fst ..
  have hbg : b ≫ (f ∣_ V) = g ≫ j := pr.lift_snd ..
  have top : IsPullback b g (f ∣_ V) j := by
    refine IsPullback.of_right ?_ hbg pr
    rw [hba, hj]
    exact sq
  exact MorphismProperty.of_isPullback (P := @IsFinite) top hf

/-- A common arrow scheme with the two endpoint squares of a restricted atlas
inherits both finiteness assertions. -/
theorem finite_endpoints_of_squares {D : Atlas S} {V : D.U.Opens}
    (hs : IsFinite (D.s ∣_ V)) (ht : IsFinite (D.t ∣_ V))
    {R U : Scheme.{u}} {i : U ⟶ D.U} (hi : range i ⊆ (V : Set D.U))
    {a : R ⟶ D.R} {s t : R ⟶ U}
    (ps : IsPullback a s D.s i) (pt : IsPullback a t D.t i) :
    IsFinite s ∧ IsFinite t :=
  ⟨finite_of_square hs hi ps, finite_of_square ht hi pt⟩

/-- Realize both finite étale endpoints on the same arrow open, using the
preimage by the target as the common domain. -/
theorem finite_etale_on_common_open {D : Atlas S} {V : D.U.Opens}
    (h : D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V) (hs : IsFinite (D.s ∣_ V)) (ht : IsFinite (D.t ∣_ V)) :
    ∃ s : (D.t ⁻¹ᵁ V).toScheme ⟶ V.toScheme,
      IsPullback (D.t ⁻¹ᵁ V).ι s D.s V.ι ∧ IsPullback (D.t ⁻¹ᵁ V).ι (D.t ∣_ V) D.t V.ι ∧
      IsFinite s ∧ Etale s ∧ IsFinite (D.t ∣_ V) ∧ Etale (D.t ∣_ V) := by
  have src : ∃ s : (D.t ⁻¹ᵁ V).toScheme ⟶ V.toScheme, IsPullback (D.t ⁻¹ᵁ V).ι s D.s V.ι := by
    rw [← h]
    exact ⟨_, (isPullback_morphismRestrict D.s V).flip⟩
  obtain ⟨s, ps⟩ := src
  have pt := (isPullback_morphismRestrict D.t V).flip
  exact ⟨s, ps, pt, finite_of_square hs V.range_ι.le ps,
    MorphismProperty.of_isPullback (P := @Etale) ps D.sourceEtale, ht,
    MorphismProperty.of_isPullback (P := @Etale) pt D.targetEtale⟩

#print axioms isMax_of_integral
#print axioms finiteOpen
#print axioms finite_on
#print axioms mem_finiteOpen
#print axioms dense_finiteOpen
#print axioms orbit
#print axioms subset_orbit
#print axioms orbit_saturated
#print axioms core
#print axioms core_le
#print axioms core_saturated
#print axioms le_core
#print axioms generic_source
#print axioms mem_core
#print axioms exists_dense_saturated_finite_le
#print axioms exists_dense_saturated_finite
#print axioms exists_of_finite_diagonal
#print axioms exists_affine
#print axioms exists_affine_over_qs
#print axioms saturated_range
#print axioms finite_of_square
#print axioms finite_endpoints_of_squares
#print axioms finite_etale_on_common_open

end Positive.Active.FiniteShrink
end
