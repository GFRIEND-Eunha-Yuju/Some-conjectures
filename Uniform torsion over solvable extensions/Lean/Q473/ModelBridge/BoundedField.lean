import Q473.ModelBridge.EndActionGeometry
import Q473.ModelBridge.EndOpen
import Q473.ModelBridge.EndOrder
import Q473.ModelBridge.EndField

/-! A uniform extension fixing the geometric endomorphisms. -/

noncomputable section
namespace Q473.ModelBridge

open Q473.Variety

variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
  {H : Type} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]

theorem endomorphism_field_bound {R : Type} [Ring R]
    (act : R →+* AddMonoid.End A.Points) (hinj : Function.Injective act)
    (hgeom : RealizesGeometricEnds act)
    (homology : R →+* Module.End ℤ H) (hf : Function.Injective homology)
    (hdim : Module.finrank ℤ H = 2 * A.dim) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ IsGalois K F ∧
      Module.finrank K F ≤ 3 ^ ((2 * A.dim) ^ 4) ∧
      ∀ σ ∈ F.fixingSubgroup, ∀ r : R, ∀ x : A.Points,
        act r ((show Field.absoluteGaloisGroup K from σ) • x) =
          (show Field.absoluteGaloisGroup K from σ) • act r x := by
  obtain ⟨hfin, hfree⟩ := end_finite_free homology hf
  let ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (R ≃ₗ[ℤ] R) :=
    endGalois act hinj hgeom.stable
  have hop : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    letI : MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) A.Points :=
      inferInstanceAs (MulAction (Field.absoluteGaloisGroup K) A.Points)
    exact open_kernel_of_geometric_action
      (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (M := A.Points)
      (fun x => A.point_stabilizer_isOpen x) act hinj ρ
      (fun σ r x => endGalois_apply act hinj hgeom.stable σ r x)
  have : Finite ρ.range := end_action_finite_range ρ hop
  obtain ⟨F, hF, hg, _, hb, _, hfix⟩ := end_field_of_range_bound ρ hop
    (end_action_card_le ρ (endRank_le A.dim homology hf hdim))
  refine ⟨F, hF, hg, hb, ?_⟩
  intro σ hσ r
  apply (endGalois_fixed_iff act hinj hgeom.stable
    (show Field.absoluteGaloisGroup K from σ) r).mp
  change ρ σ r = r
  rw [hfix σ hσ]
  rfl

/-- The canonical ring defined by the base-changed functor of points. -/
theorem geometric_end_field_bound (A : AbelianVariety K)
    (homology : ↥(geometricEndRing A) →+* Module.End ℤ H)
    (hf : Function.Injective homology) (hdim : Module.finrank ℤ H = 2 * A.dim) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ IsGalois K F ∧
      Module.finrank K F ≤ 3 ^ ((2 * A.dim) ^ 4) ∧
      ∀ σ ∈ F.fixingSubgroup, ∀ r : ↥(geometricEndRing A), ∀ x : A.Points,
        r.val ((show Field.absoluteGaloisGroup K from σ) • x) =
          (show Field.absoluteGaloisGroup K from σ) • r.val x :=
  endomorphism_field_bound (geometricEndRing A).subtype
    (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes A) homology hf hdim

end Q473.ModelBridge
