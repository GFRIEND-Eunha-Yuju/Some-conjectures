import TestRank57Fibre
import TestCone55Models

/-! A smooth effective-base model with a prime over a specified closed point. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Res.Glue Q478.TheoremSeven.Cone55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X : ComplexVariety}

/-- An SNC description of the set-theoretic fibre, together with the witness
required by `klt_evaluation`. No assertion of schematic reducedness is made. -/
def PointFibre (Y : BirationalModel X) (x : X.scheme) : Prop :=
  (∃ (n : ℕ) (D : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC D ∧
    ∀ z : Y.variety.scheme, Y.morphism z = x ↔ ∃ k, z ∈ (D k).support) ∧
  ∃ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 = x

/-- Refine *the supplied resolution*. The model map is literally the composite
of the new projective birational map with the original one. -/
theorem refine_point_model {I : Scheme.{0}} {i : I ⟶ X.scheme} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ X.structural)} {p : P.Y ⟶ X.scheme}
    (hp : P.Resolves i X.structural p) (hi : DenseRange i)
    (x : X.structural.An s₀) (hx : x.val.support ∉ range i) :
    ∃ (Y : BirationalModel X) (q : Y.variety.scheme ⟶ P.Y),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ Y.morphism = q ≫ p ∧
      Smooth Y.variety.structural ∧ PointFibre Y x.val.support := by
  have : IsDominant i := ⟨hi⟩
  have : IsDominant P.j := ⟨P.dense⟩
  have bp : Birat p := ⟨_, P.j, inferInstance, inferInstance,
    by rw [hp.comm]; infer_instance, by rw [hp.comm]; infer_instance⟩
  have := hp.projective
  have := IsProjective.isProper p
  have := bp.surjective
  obtain ⟨Z, q, proj, sur, bq, ⟨n, D, snc, cover⟩, iffE⟩ := resolve_point_fibre_prime hp x hx
  have hd := iffE.mpr (p.surjective x.val.support)
  let f := q ≫ p
  have bf : Birat f := bq.comp bp
  have := IsProjective.isProper q
  have : IsProper f := inferInstanceAs (IsProper (q ≫ p))
  have he : f ≫ X.structural = q ≫ P.π := by rw [show f = q ≫ p from rfl, Category.assoc, hp.over]
  rw [← he] at snc
  have := snc.smooth
  obtain ⟨U, j, hj, dj, ho, do'⟩ := bf
  have : Nonempty U := (j ≫ f).denseRange.nonempty
  have := isIntegral_of_isOpenImmersion (j ≫ f)
  have := irreducibleSpace_of_isDominant j
  have := (f ≫ X.structural).isIntegral_of_smooth
  have bo : Scheme.BirationalOver f (𝟙 X.scheme) :=
    (j.birationalOver f _ rfl).symm.trans ((j ≫ f).birationalOver _ _ (Category.comp_id _))
  let V : ComplexVariety := ⟨Z, f ≫ X.structural, inferInstance, inferInstance, inferInstance⟩
  let Y := makeModel (X := X) (Y := V) (normal_of_smooth (f ≫ X.structural)) f bo rfl
  exact ⟨Y, q, proj, sur, bq, rfl, snc.smooth, ⟨n, D, snc, cover⟩, hd⟩

/-- On an affine complex variety, start with the smooth locus minus the chosen
closed point. The hypotheses are just the point hypotheses of `klt_evaluation`:
we do not require that the point be singular or already have a divisorial fibre. -/
theorem exists_snc_point_model [IsAffine X.scheme] (x : X.scheme)
    (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x) :
    ∃ Y : BirationalModel X, IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧
      PointFibre Y x := by
  have : IsQuasiProjective X.structural := IsQuasiProjective.of_affine _
  let V : X.scheme.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  let U := V ⊓ X.structural.smoothLocus
  have hv : Dense (V : Set X.scheme) := V.isOpen.dense ⟨genericPoint X.scheme, hxg⟩
  have hi : DenseRange U.ι := by
    rw [DenseRange, U.range_ι]
    exact hv.inter_of_isOpen_left X.structural.dense_smoothLocus_of_perfectField V.isOpen
  have hs : Smooth (U.ι ≫ X.structural) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun z _ ↦ z.property.2
  obtain ⟨P, p, hp, _⟩ := resolve_open U.ι X.structural hs hi
  obtain ⟨a, ha⟩ := X.structural.exists_geom_of_closed s₀ hx
  have ha' : a.val.support ∉ range U.ι := by
    rw [ha, U.range_ι]
    exact fun h ↦ h.1 rfl
  obtain ⟨Y, q, hq, _, _, he, sm, H⟩ := refine_point_model (X := X) hp hi a ha'
  rw [ha] at H
  have := hp.projective
  exact ⟨Y, by rw [he]; exact IsProjective.comp q p, sm, H⟩

#print axioms refine_point_model
#print axioms exists_snc_point_model
end Q478.Discrepancy56
