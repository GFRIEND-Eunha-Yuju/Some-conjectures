import FiniteShrink
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Affine neighbourhoods of finite orbits inside the finite locus -/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Bridge434.Cech
namespace Positive.Active.FiniteShrink
universe u
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

section Norm
variable {B A : Type u} [CommRing B] [CommRing A]

private theorem det_smul_in_range {n : ℕ} (L : Module.End B (Fin n → B))
    (v : Fin n → B) : ∃ w, L w = LinearMap.det L • v := by
  have h := congrArg Matrix.toLin' (LinearMap.toMatrix' L).mul_adjugate
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', map_smul, Matrix.toLin'_one,
    LinearMap.det_toMatrix'] at h
  exact ⟨_, DFunLike.congr_fun h v⟩

/-- Multiplication on a projective summand, extended by the identity on a
complement. The determinant detects the contraction of a principal ideal up
to radical, even when the rank varies. -/
theorem exists_norm_divisibility [Algebra B A] [Module.Finite B A] [Module.Projective B A]
    (a : A) : ∃ d : B, a ∣ algebraMap B A d ∧
      ∀ b : B, a ∣ algebraMap B A b → ∃ m : ℕ, d ∣ b ^ m := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' B A
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  have pi (y : A) : p (i y) = y := DFunLike.congr_fun hi y
  let L (z : A) (b : B) : Module.End B (Fin n → B) :=
    i ∘ₗ (Algebra.lmul B A z) ∘ₗ p + b • (LinearMap.id - i ∘ₗ p)
  have act (z : A) (b : B) (v : Fin n → B) : L z b v = i (z * p v) + b • (v - i (p v)) := rfl
  have proj (z : A) (b : B) (v : Fin n → B) : p (L z b v) = z * p v := by
    rw [act, map_add, pi, map_smul, map_sub, pi, sub_self, smul_zero, add_zero]
  refine ⟨LinearMap.det (L a 1), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := det_smul_in_range (L a 1) (i 1)
    have eq := congrArg p hw
    rw [proj, map_smul, pi, Algebra.smul_def, mul_one] at eq
    exact ⟨p w, eq.symm⟩
  · rintro b ⟨z, hz⟩
    have eq : L a 1 ∘ₗ L z b = b • (LinearMap.id : Module.End B (Fin n → B)) := by
      apply LinearMap.ext
      intro v
      change L a 1 (L z b v) = b • v
      rw [act, proj, ← mul_assoc, ← hz, ← Algebra.smul_def, map_smul, one_smul, act,
        add_sub_cancel_left, smul_sub]
      abel
    have hd := congrArg LinearMap.det eq
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hd
    exact ⟨_, _, hd.symm⟩

/-- The complement of the image of a principal closed set by a finite étale
morphism of spectra is principal open. -/
theorem exists_norm_basicOpen (φ : B →+* A) (hfin : φ.Finite) (het : φ.Etale) (a : A) :
    ∃ d : B, ∀ y : PrimeSpectrum B, y ∈ PrimeSpectrum.basicOpen d ↔
      ∀ x : PrimeSpectrum A, PrimeSpectrum.comap φ x = y → x ∈ PrimeSpectrum.basicOpen a := by
  let := φ.toAlgebra
  have : Module.Finite B A := RingHom.finite_algebraMap.mp hfin
  have : Algebra.Etale B A := RingHom.etale_algebraMap.mp het
  have := Module.FinitePresentation.of_finite_of_finitePresentation B A
  have := Algebra.Smooth.flat B A
  have : Module.Projective B A := Module.Flat.projective_of_finitePresentation
  obtain ⟨d, hd, hd'⟩ := exists_norm_divisibility (B := B) a
  let I := Ideal.span ({a} : Set A)
  have he := PrimeSpectrum.closure_image_comap_zeroLocus φ I
  rw [(PrimeSpectrum.isClosedMap_comap_of_isIntegral φ hfin.to_isIntegral _
    (PrimeSpectrum.isClosed_zeroLocus _)).closure_eq] at he
  refine ⟨d, fun y ↦ ?_⟩
  rw [PrimeSpectrum.mem_basicOpen]
  constructor
  · rintro hy x rfl
    rw [PrimeSpectrum.mem_basicOpen]
    exact fun hx ↦ hy (x.asIdeal.mem_of_dvd hd hx)
  · intro hy hdy
    have h : y ∈ PrimeSpectrum.zeroLocus (Ideal.comap φ I : Set B) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      intro b hb
      obtain ⟨m, hm⟩ := hd' b (Ideal.mem_span_singleton.mp (show φ b ∈ I from hb))
      exact y.isPrime.mem_of_pow_mem m (y.asIdeal.mem_of_dvd hm hdy)
    rw [← he] at h
    obtain ⟨x, hx, hxy⟩ := h
    exact (PrimeSpectrum.mem_basicOpen a x).mp (hy x hxy)
      ((PrimeSpectrum.mem_zeroLocus x _).mp hx (Ideal.subset_span (mem_singleton a)))

end Norm

variable {X Y S : Scheme.{u}}

/-- A principal open on a finite étale cover of an affine has a principal
open as its locus of entire fibres. -/
theorem exists_fiber_basicOpen (f : X ⟶ Y) [IsAffine Y] [IsFinite f] [Etale f]
    (a : Γ(X, ⊤)) : ∃ d : Γ(Y, ⊤), ∀ y : Y, y ∈ Y.basicOpen d ↔
      ∀ x : X, f x = y → x ∈ X.basicOpen a := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have het : f.appTop.hom.Etale := by
    change (f.app ⊤).hom.Etale
    rw [f.app_eq_appLE]
    exact f.etale_appLE (isAffineOpen_top Y) ((isAffineOpen_top Y).preimage f) le_rfl
  obtain ⟨d, hd⟩ := exists_norm_basicOpen f.appTop.hom f.finite_appTop het a
  have he (x : X) : PrimeSpectrum.comap f.appTop.hom (X.toSpecΓ x) = Y.toSpecΓ (f x) := by
    rw [← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality]
    rfl
  refine ⟨d, fun y ↦ ?_⟩
  rw [← Scheme.toSpecΓ_preimage_basicOpen, ← Scheme.toSpecΓ_preimage_basicOpen X]
  change Y.toSpecΓ y ∈ PrimeSpectrum.basicOpen d ↔
    ∀ x : X, f x = y → X.toSpecΓ x ∈ PrimeSpectrum.basicOpen a
  rw [hd]
  constructor
  · rintro h x rfl
    exact h _ (he x)
  · intro h z hz
    obtain ⟨x, rfl⟩ := X.toSpecΓ.surjective z
    exact h x (Y.toSpecΓ.injective ((he x).symm.trans hz))

/-- Prime avoidance on an affine scheme, applied to any finite set of points. -/
theorem exists_basicOpen_of_finite [IsAffine X] {F : Set X} (hF : F.Finite)
    {W : X.Opens} (hFW : F ⊆ (W : Set X)) :
    ∃ b : Γ(X, ⊤), X.basicOpen b ≤ W ∧ F ⊆ (X.basicOpen b : Set X) := by
  rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst F
    exact ⟨0, by simp, empty_subset _⟩
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (X.toSpecΓ.isClosedMap _ W.isOpen.isClosed_compl)
  let P (z : X) := (X.toSpecΓ z).asIdeal
  have key (z : X) : I ≤ P z ↔ z ∉ W := by
    change X.toSpecΓ z ∈ PrimeSpectrum.zeroLocus (I : Set Γ(X, ⊤)) ↔ _
    rw [← hI, X.toSpecΓ.injective.mem_set_image]
    rfl
  have hn : ¬ (I : Set Γ(X, ⊤)) ⊆ ⋃ z ∈ F, (P z : Set Γ(X, ⊤)) := by
    rw [Ideal.subset_union_prime_finite hF x x (fun z _ _ _ ↦ (X.toSpecΓ z).isPrime)]
    rintro ⟨z,hz,h⟩
    exact (key z).mp h (hFW hz)
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hn
  refine ⟨b, ?_, ?_⟩ <;> rw [← Scheme.toSpecΓ_preimage_basicOpen]
  · intro z hz
    by_contra h
    exact (PrimeSpectrum.mem_basicOpen b (X.toSpecΓ z)).mp hz ((key z).mpr h hb)
  · intro z hz
    exact (PrimeSpectrum.mem_basicOpen b (X.toSpecΓ z)).mpr fun h ↦
      hb' (mem_iUnion₂.mpr ⟨z, hz, h⟩)

variable (D : Atlas S)

private theorem not_mem_orbit_compl (F : Set D.U) (x : D.U) :
    x ∉ orbit D Fᶜ ↔ ∀ r : D.R, D.s r = x → D.t r ∈ F := by
  have hinv (r : D.R) : D.s (D.inv r) = D.t r ∧ D.t (D.inv r) = D.s r := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, D.inv_s, D.inv_t]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro h r rfl
    by_contra hn
    exact h ⟨D.inv r, show D.s (D.inv r) ∉ F by rwa [(hinv r).1], (hinv r).2⟩
  · rintro h ⟨r, hr, rfl⟩
    exact hr ((hinv r).2 ▸ h (D.inv r) (hinv r).1)

/-- The points whose whole orbit belongs to a principal open form an affine
saturated open as soon as the source is finite over that principal open. -/
theorem affine_orbit_basicOpen [IsAffine D.U] (b : Γ(D.U, ⊤))
    (hs : IsFinite (D.s ∣_ D.U.basicOpen b)) :
    ∃ V : D.U.Opens, IsAffineOpen V ∧ V ≤ D.U.basicOpen b ∧ D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧
      ∀ x : D.U, x ∈ V ↔ ∀ r : D.R, D.s r = x → D.t r ∈ D.U.basicOpen b := by
  let B := D.U.basicOpen b
  have : IsAffine B.toScheme := (isAffineOpen_top _).basicOpen b
  have : Etale (D.s ∣_ B) := MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_morphismRestrict D.s B).flip D.sourceEtale
  let k := (D.s ⁻¹ᵁ B).ι ≫ D.t
  let a := k.appTop b
  obtain ⟨d, hd⟩ := exists_fiber_basicOpen (D.s ∣_ B) a
  let V := B.ι ''ᵁ B.toScheme.basicOpen d
  have ht (r : (D.s ⁻¹ᵁ B).toScheme) :
      r ∈ (D.s ⁻¹ᵁ B).toScheme.basicOpen a ↔ D.t r.val ∈ B := by
    rw [show (D.s ⁻¹ᵁ B).toScheme.basicOpen a = k ⁻¹ᵁ B from
      (Scheme.preimage_basicOpen_top k b).symm]
    rfl
  have key (x : D.U) : x ∈ V ↔ ∀ r : D.R, D.s r = x → D.t r ∈ B := by
    constructor
    · rintro ⟨y, hy, rfl⟩ r hr
      have hm : r ∈ D.s ⁻¹ᵁ B := show D.s r ∈ B from hr.symm ▸ y.property
      apply (ht ⟨r,hm⟩).mp
      exact (hd y).mp hy _ (Subtype.ext ((morphismRestrict_base_coe D.s B _).trans hr))
    · intro h
      have hx : x ∈ B := by
        have e := h (D.unit x) (by rw [← Scheme.Hom.comp_apply, D.unit_s]; rfl)
        rw [← Scheme.Hom.comp_apply, D.unit_t] at e
        exact e
      refine ⟨⟨x,hx⟩, (hd _).mpr ?_, rfl⟩
      intro r hr
      exact (ht r).mpr (h _ ((morphismRestrict_base_coe D.s B r).symm.trans
        (congrArg Subtype.val hr)))
  have eq : (V : Set D.U) = (orbit D (B : Set D.U)ᶜ)ᶜ :=
    Set.ext fun x ↦ (key x).trans (not_mem_orbit_compl D B x).symm
  refine ⟨V, B.ι.isAffineOpen_iff_of_isOpenImmersion.mpr ((isAffineOpen_top _).basicOpen d),
    ?_, ?_, key⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · apply SetLike.coe_injective
    change D.s ⁻¹' (V : Set D.U) = D.t ⁻¹' (V : Set D.U)
    rw [eq, preimage_compl, preimage_compl, orbit_saturated]

/-- Finiteness on an open passes to any smaller open. -/
theorem finite_restrict_of_le {f : X ⟶ Y} {V W : Y.Opens} (hf : IsFinite (f ∣_ W))
    (h : V ≤ W) : IsFinite (f ∣_ V) :=
  finite_of_square hf (by rw [V.range_ι]; exact h) (isPullback_morphismRestrict f V).flip

/-- A finite set in the finite locus has finite orbit. -/
theorem finite_orbit {W : D.U.Opens} (hs : IsFinite (D.s ∣_ W)) {F : Set D.U}
    (hF : F.Finite) (hFW : F ⊆ (W : Set D.U)) : (orbit D F).Finite := by
  apply Set.Finite.image
  apply hF.preimage'
  intro x hx
  let y : W := ⟨x, hFW hx⟩
  apply (((D.s ∣_ W).finite_preimage_singleton y).image (D.s ⁻¹ᵁ W).ι).subset
  intro r hr
  change D.s r = x at hr
  have hm : r ∈ D.s ⁻¹ᵁ W := show D.s r ∈ W from hr.symm ▸ hFW hx
  exact ⟨⟨r,hm⟩, Subtype.ext ((morphismRestrict_base_coe D.s W _).trans hr), rfl⟩

/-- Every finite subset of a saturated open with finite source admits a
saturated affine neighbourhood inside that open. -/
theorem exists_saturated_affine_finite_le [IsAffine D.U] {W : D.U.Opens}
    (hw : D.s ⁻¹ᵁ W = D.t ⁻¹ᵁ W) (hs : IsFinite (D.s ∣_ W)) {F : Set D.U}
    (hF : F.Finite) (hFW : F ⊆ (W : Set D.U)) :
    ∃ V : D.U.Opens, F ⊆ (V : Set D.U) ∧ V ≤ W ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) := by
  have hO : orbit D F ⊆ (W : Set D.U) := by
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ D.t ⁻¹ᵁ W
    rw [← hw]
    exact hFW hr
  obtain ⟨b, hb, hOb⟩ := exists_basicOpen_of_finite (finite_orbit D hs hF hFW) hO
  obtain ⟨V, ha, hv, hsat, hmem⟩ := affine_orbit_basicOpen D b (finite_restrict_of_le hs hb)
  exact ⟨V, fun x hx ↦ (hmem x).mpr fun r hr ↦ hOb ⟨r, show D.s r ∈ F by rwa [hr], rfl⟩,
    hv.trans hb, ha, hsat, finite_restrict_of_le hs (hv.trans hb)⟩

/-- A nonempty saturated affine open with both endpoints finite. -/
theorem exists_saturated_affine_finite_both [IsAffine D.U] [QuasiSeparatedSpace S]
    [Nonempty D.U] : ∃ V : D.U.Opens, (V : Set D.U).Nonempty ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  obtain ⟨W, ⟨x, hx⟩, _, hw, hs, ht⟩ := exists_affine_over_qs D
  obtain ⟨V, hV, hl, ha, hsat, hfin⟩ := exists_saturated_affine_finite_le D hw hs
    (finite_singleton x) (singleton_subset_iff.mpr hx)
  exact ⟨V, ⟨x,hV rfl⟩, ha, hsat, hfin, finite_restrict_of_le ht hl⟩

/-- Interface for the affine quotient of the finite-source groupoid. -/
theorem exists_saturated_affine_finite [IsAffine D.U] [QuasiSeparatedSpace S]
    [Nonempty D.U] : ∃ V : D.U.Opens, (V : Set D.U).Nonempty ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) := by
  obtain ⟨V, hne, ha, hsat, hs, _⟩ := exists_saturated_affine_finite_both D
  exact ⟨V, hne, ha, hsat, hs⟩

/-- The orbit quotient entry point, with the same tuple as
`exists_saturated_affine_finite`. -/
theorem exists_nonempty_affine [IsAffine D.U] [QuasiSeparatedSpace S] [Nonempty D.U] :
    ∃ V : D.U.Opens, (V : Set D.U).Nonempty ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) :=
  exists_saturated_affine_finite D

/-- A prescribed nonempty saturated open meets the dense finite locus.
Inside the intersection we can shrink to a saturated affine neighbourhood. -/
theorem exists_nonempty_affine_le [IsAffine D.U] [QuasiSeparatedSpace S]
    (O : D.U.Opens) (hne : (O : Set D.U).Nonempty) (ho : D.s ⁻¹ᵁ O = D.t ⁻¹ᵁ O) :
    ∃ V : D.U.Opens, V ≤ O ∧ (V : Set D.U).Nonempty ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) := by
  obtain ⟨W, hd, hw, hs, ht⟩ := exists_of_finite_diagonal D
  obtain ⟨x, hx⟩ := hd.inter_open_nonempty (O : Set D.U) O.isOpen hne
  have hsat : D.s ⁻¹ᵁ (O ⊓ W) = D.t ⁻¹ᵁ (O ⊓ W) := by
    change D.s ⁻¹ᵁ O ⊓ D.s ⁻¹ᵁ W = D.t ⁻¹ᵁ O ⊓ D.t ⁻¹ᵁ W
    rw [ho, hw]
  have hfin : IsFinite (D.s ∣_ (O ⊓ W)) := finite_restrict_of_le hs inf_le_right
  obtain ⟨V, hxV, hl, ha, hV, hsV⟩ := exists_saturated_affine_finite_le D hsat hfin
    (finite_singleton x) (singleton_subset_iff.mpr hx)
  exact ⟨V, hl.trans inf_le_left, ⟨x, hxV rfl⟩, ha, hV, hsV,
    finite_restrict_of_le ht (hl.trans inf_le_right)⟩

/-- Shrink inside a specified saturated dense open of a nonempty affine atlas. -/
theorem exists_nonempty_affine_le_dense [IsAffine D.U] [QuasiSeparatedSpace S]
    [Nonempty D.U] (O : D.U.Opens) (hd : Dense (O : Set D.U))
    (ho : D.s ⁻¹ᵁ O = D.t ⁻¹ᵁ O) :
    ∃ V : D.U.Opens, V ≤ O ∧ (V : Set D.U).Nonempty ∧ IsAffineOpen V ∧
      D.s ⁻¹ᵁ V = D.t ⁻¹ᵁ V ∧ IsFinite (D.s ∣_ V) ∧ IsFinite (D.t ∣_ V) :=
  exists_nonempty_affine_le D O hd.nonempty ho

#print axioms exists_norm_divisibility
#print axioms exists_norm_basicOpen
#print axioms exists_fiber_basicOpen
#print axioms exists_basicOpen_of_finite
#print axioms affine_orbit_basicOpen
#print axioms finite_restrict_of_le
#print axioms finite_orbit
#print axioms exists_saturated_affine_finite_le
#print axioms exists_saturated_affine_finite_both
#print axioms exists_saturated_affine_finite
#print axioms exists_nonempty_affine
#print axioms exists_nonempty_affine_le
#print axioms exists_nonempty_affine_le_dense

end Positive.Active.FiniteShrink
end
