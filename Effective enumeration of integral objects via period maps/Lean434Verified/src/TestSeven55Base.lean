import TestSeven55Places

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections

/-! # Comparison over Spec 𝓞 and the genuine generic point of the open -/

def spEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : Sp B ≅ Sp A where
  hom := Sp.map e.toRingHom
  inv := Sp.map e.symm.toRingHom
  hom_inv_id := by
    rw [← Sp.map_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from
      RingHom.ext fun x ↦ e.apply_symm_apply x, Sp.map_id]
  inv_hom_id := by
    rw [← Sp.map_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from
      RingHom.ext fun x ↦ e.symm_apply_apply x, Sp.map_id]

def fieldIso : Sp ℚ ≅ Sp K₀ := spEquiv rational

def toIntegers : Sp Ground ⟶ Sp (𝓞 K₀) :=
  Sp.map (algebraMap ℤ Ground) ≫ (spEquiv integers).hom

instance toIntegers_open : IsOpenImmersion toIntegers := by
  have : IsLocalization.Away (6 : ℤ) Ground := sixth_away
  have : IsOpenImmersion (Sp.map (algebraMap ℤ Ground)) :=
    IsOpenImmersion.of_isLocalization (6 : ℤ)
  unfold toIntegers
  infer_instance

private theorem over_six (y : PrimeSpectrum ℤ) :
    (spEquiv integers).hom y ∈ baseOpen ↔ y ∈ PrimeSpectrum.basicOpen (6 : ℤ) := by
  rw [base_mem, PrimeSpectrum.mem_basicOpen]
  change integers 6 ∉ y.asIdeal ↔ _
  rw [map_ofNat]

theorem base_range : Set.range toIntegers = Set.range baseOpen.ι := by
  have : IsLocalization.Away (6 : ℤ) Ground := sixth_away
  have h : Set.range (Sp.map (algebraMap ℤ Ground)) =
      (PrimeSpectrum.basicOpen (6 : ℤ) : Set (PrimeSpectrum ℤ)) :=
    PrimeSpectrum.localization_away_comap_range Ground (6 : ℤ)
  rw [Scheme.Opens.range_ι]
  ext x
  obtain ⟨y,rfl⟩ := (spEquiv integers).hom.homeomorph.surjective x
  refine Iff.trans ?_ (over_six y).symm
  change (spEquiv integers).hom y ∈ Set.range toIntegers ↔
    y ∈ (PrimeSpectrum.basicOpen (6 : ℤ) : Set (PrimeSpectrum ℤ))
  rw [← h]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,(spEquiv integers).hom.isOpenEmbedding.injective ht⟩
  · rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩

/-- This is an isomorphism of schemes over the integer ring, not a bijection
of the underlying topological spaces. -/
def baseIso : Sp Ground ≅ (placeOpen K₀ (products rows)).toScheme :=
  IsOpenImmersion.isoOfRangeEq toIntegers baseOpen.ι base_range

theorem base_over : baseIso.hom ≫ baseOpen.ι = toIntegers :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

private theorem integral_map (f g : 𝓞 K₀ →+* ℚ) : f = g := by
  have h := RingHom.ext_int (f.comp integers.symm.toRingHom) (g.comp integers.symm.toRingHom)
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := integers.symm.surjective x
  exact DFunLike.congr_fun h a

theorem generic_square : Seven53.genericPoint ≫ baseIso.hom = fieldIso.hom ≫ presentation.generic := by
  apply (cancel_mono baseOpen.ι).mp
  rw [Category.assoc, base_over, Category.assoc, presentation.generic_over]
  change Sp.map (algebraMap Ground ℚ) ≫ Sp.map (algebraMap ℤ Ground) ≫ Sp.map integers.toRingHom =
    Sp.map rational.toRingHom ≫ Sp.map (algebraMap (𝓞 K₀) K₀)
  rw [← Sp.map_comp, ← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (integral_map _ _)

theorem field_square : Sp.map (algebraMap ℚ ℂ) ≫ fieldIso.hom = Sp.map embedding := by
  change Sp.map (algebraMap ℚ ℂ) ≫ Sp.map rational.toRingHom = _
  rw [← Sp.map_comp,embedding_eq]

theorem complex_square : Seven53.complexPoint ≫ baseIso.hom = Sp.map embedding ≫ presentation.generic := by
  unfold Seven53.complexPoint
  rw [Category.assoc, generic_square, ← Category.assoc, field_square]

end Q478.TheoremSeven.Seven55
end
