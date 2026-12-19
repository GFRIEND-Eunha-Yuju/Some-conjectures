import TestVanish57Boundary
import TestPower60PositivePrincipal
import TestPower60PositiveOpen

/-! A single log refinement, with a common principal isomorphism locus for
both models. Its complement is simultaneously the entire labelled SNC boundary
and the zero set of one nonzero scalar from the affine base. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55 Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X : ComplexVariety} (Y : BirationalModel X) (x : X.scheme)
    (hx : IsClosed ({x} : Set X.scheme))

/-- The witnesses for `LogPoint` can be chosen with an ample unit complement,
exactly over `D(r)`. In particular the same `r` vanishes on every labelled
component, including components not mapping to the chosen point. -/
theorem log_refinement_positive [IsAffine X.scheme] [IsProjective Y.morphism]
    [Smooth Y.variety.structural] (hxg : genericPoint X.scheme ≠ x) :
    ∃ (W : BirationalModel X) (q : W.variety.scheme ⟶ Y.variety.scheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ W.morphism = q ≫ Y.morphism ∧
      IsProjective W.morphism ∧ Smooth W.variety.structural ∧ LogPoint W x hx ∧
      ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r ∈ (X.scheme.toSpecΓ x).asIdeal ∧
        IsIso (Y.morphism ∣_ X.scheme.basicOpen r) ∧
        IsIso (W.morphism ∣_ X.scheme.basicOpen r) ∧
        Scheme.AmpleUnit (Y.morphism ⁻¹ᵁ X.scheme.basicOpen r : Set Y.variety.scheme) ∧
        Scheme.AmpleUnit (W.morphism ⁻¹ᵁ X.scheme.basicOpen r : Set W.variety.scheme) ∧
        ∃ (n : ℕ) (D : Fin n → W.variety.scheme.IdealSheafData),
          W.variety.structural.SNC D ∧
          (∀ k, IsIrreducible ((D k).support : Set W.variety.scheme)) ∧
          (∀ E : PrimeDivisor W.variety.scheme, (∀ k, E.1 ∉ (D k).support) →
            Order.coheight (W.morphism E.1) = 1 ∧ W.morphism E.1 ≠ x) ∧
          (∀ z, W.morphism z ∈ X.scheme.basicOpen r ↔ ∀ k, z ∉ (D k).support) ∧
          ∀ z, r ∈ (X.scheme.toSpecΓ (W.morphism z)).asIdeal ↔ ∃ k, z ∈ (D k).support := by
  have := Y.proper
  have := IsProjective.isQuasiProjective Y.morphism
  have : IsQuasiProjective X.structural := IsQuasiProjective.of_affine _
  have : IsQuasiProjective Y.variety.structural := by
    rw [← Y.over_base]; exact IsQuasiProjective.comp _ _
  obtain ⟨U, a, oa, da, ofa, dfa⟩ := birat_of_over Y.morphism (model_birational Y)
  obtain ⟨r, i, nr, rx, oi, di, ei, _, isoY, ri, ai⟩ :=
    positive_basic_open Y.morphism a x hx hxg
  let T := X.scheme.basicOpen r
  have hi : IsOpenImmersion (i ≫ Y.morphism) := by rw [ei]; infer_instance
  have away : x ∉ range (i ≫ Y.morphism) := by
    rw [ei, Scheme.Opens.range_ι]
    exact fun h => (basicOpen_iff_notMem r x).mp h rx
  let I := (pointIdeal x hx).comap Y.morphism
  have unit : I.comap i = ⊤ := by
    unfold I; rw [← Scheme.IdealSheafData.comap_comp]; exact away_point x hx _ away
  obtain ⟨Z, q, j, pq, bq, sq, oj, dj, eq, hc, aj, rq, n, D, snc, ir, off⟩ :=
    principal_positive Y.variety.structural i i.denseRange inferInstance I unit ai
  have := IsProjective.isProper q
  let f := q ≫ Y.morphism
  have pf : IsProjective f := IsProjective.comp _ _
  have := IsProjective.isProper f
  have : IsDominant j := ⟨dj⟩
  have ef : j ≫ f = i ≫ Y.morphism := by rw [show f = q ≫ Y.morphism from rfl, ← Category.assoc, eq]
  have : IsOpenImmersion (j ≫ f) := by rw [ef]; exact hi
  have : IsDominant (j ≫ f) := by rw [ef]; infer_instance
  have : Nonempty T.toScheme := (j ≫ f).denseRange.nonempty
  have := isIntegral_of_isOpenImmersion (j ≫ f)
  have := irreducibleSpace_of_isDominant j
  have ef' : f ≫ X.structural = q ≫ Y.variety.structural := by
    rw [show f = q ≫ Y.morphism from rfl, Category.assoc, Y.over_base]
  rw [← ef'] at snc
  have := snc.smooth
  have := (f ≫ X.structural).isIntegral_of_smooth
  have bo : Scheme.BirationalOver f (𝟙 X.scheme) :=
    (j.birationalOver f _ rfl).symm.trans ((j ≫ f).birationalOver _ _ (Category.comp_id _))
  let W := makeModel (X := X) (Y := overBase f) (normal_of_smooth (f ≫ X.structural)) f bo rfl
  have cart : ((pointIdeal x hx).comap f).IsCartier := by
    unfold f; rw [Scheme.IdealSheafData.comap_comp]; exact hc
  have outside (E : PrimeDivisor Z) (hE : ∀ k, E.1 ∉ (D k).support) :
      Order.coheight (f E.1) = 1 ∧ f E.1 ≠ x := by
    obtain ⟨u, hu⟩ := (off E.1).mpr hE
    rw [← hu, ← Scheme.Hom.comp_apply]
    refine ⟨(coheight_eq_of_isOpenImmersion _).trans ((coheight_eq_of_isOpenImmersion j).symm.trans ?_), ?_⟩
    · rw [hu]; exact E.2
    · rw [ef]; exact fun h ↦ away ⟨u, h⟩
  have isoW := (dense_section_open f T j (ef.trans ei)).1
  rw [ri] at ai rq
  have rj : (f ⁻¹ᵁ T : Set Z) = range j := rq
  have hr (z : Z) : f z ∈ T ↔ ∀ k, z ∉ (D k).support := by
    change z ∈ (f ⁻¹ᵁ T : Set Z) ↔ _
    rw [rj]; exact off z
  refine ⟨W, q, pq, sq, bq, rfl, pf, snc.smooth, ⟨cart, n, D, snc, ir, outside⟩,
    r, nr, rx, isoY, isoW, ai, rj.symm ▸ aj, n, D, snc, ir, outside, hr, ?_⟩
  intro z
  change r ∈ (X.scheme.toSpecΓ (f z)).asIdeal ↔ _
  rw [← not_iff_not, ← basicOpen_iff_notMem, not_exists]
  exact hr z

#print axioms log_refinement_positive
end Q478.Power60
