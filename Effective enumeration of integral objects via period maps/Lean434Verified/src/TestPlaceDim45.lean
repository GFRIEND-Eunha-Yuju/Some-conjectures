import PMRoute42

/-! Dimension of the finite quotient on an arithmetic place sheet. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open Positive Positive.Active Positive.PathGeneration
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i
namespace Positive.Whole.ConnectedCurve

section Dimension
variable {X Y : Scheme.{0}}

/-- A finite surjection lifts specializations and preserves the height of each point. -/
private theorem dim_le_of_finite_surjective (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  refine iSup_le fun y ↦ ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  have hh : Order.height x = Order.height (f x) := by
    refine Order.height_eq_of_strictMono f f.strictMono_of_locallyQuasiFinite ?_ x
    intro a b hb
    obtain ⟨a', ha', rfl⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hb.le)
    exact ⟨a', lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ha')
      (fun h ↦ hb.not_ge (f.continuous.specialization_monotone h)), rfl⟩
  rw [← hh]
  exact Scheme.height_le_dim x

open private finite_surj_spec affine_dim from WholeConnectedCurve

variable {K F : Type} [Field K] [Field F] {ρ : K →+* F}
  {z : X ⟶ Sp K} {u : Y ⟶ X} {y : Y ⟶ Sp F}

/-- Noether normalization of a nonempty affine chart gives a finite map to the
same affine space after extension, without any geometric irreducibility assumption. -/
private theorem affine_field_pullback_dim_le [IsAffine X] [LocallyOfFiniteType z]
    (sq : IsPullback u y z (Sp.map ρ)) (x : X) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  let R : Type := Γ(X, ⊤)
  let i : Sp R ⟶ X := X.isoSpec.inv
  let := (Spec.preimage (i ≫ z)).hom.toAlgebra
  have e : Sp.map (algebraMap K R) = i ≫ z := Spec.map_preimage _
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      (show LocallyOfFiniteType (Sp.map (algebraMap K R)) from e.symm ▸ inferInstance))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have : Nontrivial R := inferInstanceAs (Nontrivial Γ(X, ⊤))
  obtain ⟨n, g, hg, hf⟩ := exists_finite_inj_algHom_of_fg K R
  let v := Sp.map g.toRingHom
  have : IsFinite v := (IsFinite.SpecMap_iff _).mpr hf
  have : Surjective v := finite_surj_spec g.toRingHom hg hf
  let j := AffineSpace.SpecIso (Fin n) (.of K)
  let f := X.isoSpec.hom ≫ v ≫ j.inv
  have he : f ≫ (AffineSpace (Fin n) (Sp K) ↘ Sp K) = z := by
    unfold f j v
    rw [Category.assoc, Category.assoc, AffineSpace.SpecIso_inv_over]
    change X.isoSpec.hom ≫ Sp.map g.toRingHom ≫ Sp.map (algebraMap K (MvPolynomial (Fin n) K)) = z
    have eq : g.toRingHom.comp (algebraMap K (MvPolynomial (Fin n) K)) = algebraMap K R :=
      g.comp_algebraMap
    rw [← Sp.map_comp, eq, e]
    exact X.isoSpec.hom_inv_id_assoc z
  have hn := dim_le_of_finite_surjective f
  rw [affine_dim] at hn
  let t := AffineSpace.isPullback_map (n := Fin n) (Sp.map ρ)
  let w : u ≫ f ≫ (AffineSpace (Fin n) (Sp K) ↘ Sp K) = y ≫ Sp.map ρ := by rw [he, sq.w]
  let b := t.lift (u ≫ f) y w
  have sb : IsPullback u b f (AffineSpace.map (Fin n) (Sp.map ρ)) := by
    refine IsPullback.of_bot ?_ (t.lift_fst ..).symm t
    unfold b
    rw [t.lift_snd, he]
    exact sq
  have : IsFinite b := MorphismProperty.of_isPullback (P := @IsFinite) sb inferInstance
  exact b.dim_le_of_locallyQuasiFinite.trans ((affine_dim F n).le.trans hn)

/-- Localize at the image of each point. Coheight is unchanged on an open subset. -/
theorem field_pullback_dim_le [LocallyOfFiniteType z] (sq : IsPullback u y z (Sp.map ρ)) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun a ↦ ?_
  obtain ⟨U, hU, ha, -⟩ := exists_isAffineOpen_mem_and_subset (show u a ∈ (⊤ : X.Opens) from trivial)
  have : IsAffine U.toScheme := hU
  let a' : (u ⁻¹ᵁ U).toScheme := ⟨a, ha⟩
  have h := affine_field_pullback_dim_le ((isPullback_morphismRestrict u U).paste_vert sq) ⟨u a, ha⟩
  change (Order.coheight ((u ⁻¹ᵁ U).ι a') : WithBot ℕ∞) ≤ _
  rw [coheight_eq_of_isOpenImmersion]
  exact (Scheme.coheight_le_dim a').trans (h.trans U.ι.dim_le_of_locallyQuasiFinite)
end Dimension

section Place
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  FinitePatch.onto FinitePatch.fin FinitePatch.inc
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ} (P : PlaceSheet ρ L z α l)

/-- The chart lies in the original normalization window and covers its finite quotient. -/
theorem place_dim_le_complex : topologicalKrullDim P.Q.O.X ≤ topologicalKrullDim P.Y := by
  have hw : IsOpenImmersion ((P.Q.v.hom ≫ P.C.e.hom) ≫ P.N.O.ι.fromNormalization) := by
    apply window_open_of_normalization
    rw [P.N.O.range_ι]
    rintro _ ⟨x, rfl⟩
    exact P.hQ (Set.mem_range_self x)
  exact (dim_le_of_finite_surjective P.Q.g.hom).trans
    ((P.Q.v.hom ≫ P.C.e.hom) ≫ P.N.O.ι.fromNormalization).dim_le_of_locallyQuasiFinite

/-- The place sheet itself suffices: finite type descends along the field extension. -/
theorem place_dim_le : topologicalKrullDim P.Q.O.X ≤ topologicalKrullDim Z := by
  obtain ⟨hc, hs, hf⟩ := Bridge434.Cech.field_fpqc ρ
  have hρ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (Sp.map ρ) :=
    ⟨⟨hs, hf⟩, hc⟩
  have : LocallyOfFiniteType z := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @LocallyOfFiniteType) P.sq.flip hρ P.ft
  exact (place_dim_le_complex P).trans (field_pullback_dim_le P.sq)
end Place

#check place_dim_le
#print axioms place_dim_le
end Positive.Whole.ConnectedCurve
