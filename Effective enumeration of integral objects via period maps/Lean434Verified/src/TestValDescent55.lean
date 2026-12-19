import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume

/-! Descent of the complete linear series under proper birational morphisms.
The source need only be integral; normality is used on the target alone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry Volume
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z] {K : Type} [Field K]

section Normal
variable [IsLocallyNoetherian X] (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
  {t : Z ⟶ X} [IsProper t] (ht : Birat t)

include hn ht in
/-- Restrict upstairs to the isomorphism locus, extend across all missing
points downstairs by Hartogs, then compare at the generic point upstairs. -/
theorem descend_reg_birat {L : X.Line} {z : Z.Raw} (hz : (t.lineMap L).Reg z) :
    ∃! s : X.Raw, L.Reg s ∧ t.rawMap s = z := by
  have := ht.isDominant
  have := Opens.isDominant_ι ht.dense_preimage_isoLocus
  have : Nonempty (t ⁻¹ᵁ isoLocus t) := Set.nonempty_coe_sort.mpr ht.dense_preimage_isoLocus.nonempty
  have cover (x : X) (hx : IsDiscreteValuationRing (X.presheaf.stalk x)) :
      x ∈ Set.range (t ∣_ isoLocus t ≫ (isoLocus t).ι) := by
    obtain ⟨y,hy⟩ := (t ∣_ isoLocus t).surjective ⟨x,ht.mem_isoLocus_of_valuationRing x⟩
    exact ⟨y,congrArg (isoLocus t).ι hy⟩
  have hreg : ((t ∣_ isoLocus t ≫ (isoLocus t).ι).lineMap L).Reg
      ((t ⁻¹ᵁ isoLocus t).ι.rawMap z) := by
    rw [morphismRestrict_ι, Scheme.Hom.comp_lineMap]
    exact hz.pull _
  obtain ⟨s,hs,e⟩ := extends_of_dvr hn cover hreg
  rw [morphismRestrict_ι, Scheme.Hom.comp_rawMap, RingHom.comp_apply] at e
  have he : t.rawMap s = z := by
    apply (hs.pull t).eq_of_atGen_eq hz
    apply (t ⁻¹ᵁ isoLocus t).ι.mapFn.injective
    rw [← Scheme.Hom.atGen_rawMap, ← Scheme.Hom.atGen_rawMap, e]
  refine ⟨s,⟨hs,he⟩,?_⟩
  rintro r ⟨hr,er⟩
  apply hr.eq_of_atGen_eq hs
  apply t.mapFn.injective
  rw [← t.atGen_rawMap, ← t.atGen_rawMap, er, he]

/-- The linear equivalence is the actual pullback on generic values. -/
def sectionsEquiv_birat (π : X ⟶ Sp K) (L : X.Line) :
    letI := π.spFn.toAlgebra
    letI := (t ≫ π).spFn.toAlgebra
    sections π L ≃ₗ[K] sections (t ≫ π) (t.lineMap L) := by
  letI := π.spFn.toAlgebra
  letI := (t ≫ π).spFn.toAlgebra
  have := ht.isDominant
  let f : sections π L →ₗ[K] sections (t ≫ π) (t.lineMap L) := {
    toFun := fun x ↦ ⟨t.mapFn x.val, by
      obtain ⟨s,hs,e⟩ := x.property
      exact ⟨t.rawMap s, hs.pull t, (t.atGen_rawMap s).trans (congrArg t.mapFn e)⟩⟩
    map_add' := fun x y ↦ Subtype.ext (map_add t.mapFn x.val y.val)
    map_smul' := by
      intro c x
      apply Subtype.ext
      change t.mapFn (π.spFn c * x.val) = (t ≫ π).spFn c * t.mapFn x.val
      rw [map_mul, t.spFn_comp] }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (t.mapFn.injective (congrArg Subtype.val h))
  · rintro ⟨_,z,hz,rfl⟩
    obtain ⟨s,⟨hs,e⟩,_⟩ := descend_reg_birat hn ht hz
    refine ⟨⟨X.atGen s,s,hs,rfl⟩,Subtype.ext ?_⟩
    exact (t.atGen_rawMap s).symm.trans (congrArg Z.atGen e)

theorem sectionsEquiv_birat_apply (π : X ⟶ Sp K) (L : X.Line) :
    letI := π.spFn.toAlgebra
    letI := (t ≫ π).spFn.toAlgebra
    letI := ht.isDominant
    ∀ s : sections π L, (sectionsEquiv_birat hn ht π L s).val = t.mapFn s.val := by
  intro s
  rfl

include hn ht in
/-- No finiteness or characteristic assumption on the field is needed. -/
theorem h0_birat_normal (π : X ⟶ Sp K) (L : X.Line) :
    h0 (t ≫ π) (t.lineMap L) = h0 π L := by
  let := π.spFn.toAlgebra
  let := (t ≫ π).spFn.toAlgebra
  exact (sectionsEquiv_birat hn ht π L).finrank_eq.symm

end Normal

/-- Smooth target, arbitrary field, proper birational map. -/
theorem h0_birat (π : X ⟶ Sp K) [Smooth π] {t : Z ⟶ X} [IsProper t]
    (ht : Birat t) (L : X.Line) : h0 (t ≫ π) (t.lineMap L) = h0 π L := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact h0_birat_normal (normal_of_smooth π) ht π L

/-- The open can be given by an arbitrary open immersion, as in a
principalization, and the section need not be known to be an open immersion. -/
theorem h0_of_dominant_section (π : X ⟶ Sp K) [Smooth π] {t : Z ⟶ X} [IsProper t]
    {W : Scheme.{0}} {j : W ⟶ X} [IsOpenImmersion j] (hj : DenseRange j)
    {s : W ⟶ Z} (hs : DenseRange s) (e : s ≫ t = j) (L : X.Line) :
    h0 (t ≫ π) (t.lineMap L) = h0 π L := by
  have : IsDominant j := ⟨hj⟩
  have : IsDominant s := ⟨hs⟩
  exact h0_birat π (Birat.of_dominant_section e) L

/-- Dense section over a dense open, with properness deduced from the
structural morphisms. In particular this applies to projective models. -/
theorem h0_of_dense_section (π : X ⟶ Sp K) [Smooth π] [IsSeparated π]
    (t : Z ⟶ X) [IsProper (t ≫ π)] {U : X.Opens} (hU : Dense (U : Set X))
    (s : U.toScheme ⟶ Z) (hs : DenseRange s) (e : s ≫ t = U.ι) (L : X.Line) :
    h0 (t ≫ π) (t.lineMap L) = h0 π L := by
  have := IsProper.of_comp t π
  exact h0_of_dominant_section π (by rw [DenseRange, U.range_ι]; exact hU) hs e L

end Positive.Active.Deng.Growth55
