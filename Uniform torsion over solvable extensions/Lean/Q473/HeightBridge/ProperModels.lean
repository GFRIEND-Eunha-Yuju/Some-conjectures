import Q473.HeightBridge.IntegralCharts

/-!
# Regular functions along a section over a local ring

The external geometric inputs are a model with an open cover carrying
regular units and regular ratios, and extensions of the given points to
the local ring. The latter come from the valuative criterion for properness.
Compatibility of the given values is imposed only over the field.
-/

open CategoryTheory AlgebraicGeometry

namespace Q473.Height

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

/-- An open containing the reduction of a section contains its whole image. -/
theorem section_over_local_ring {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (σ : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : σ (IsLocalRing.closedPoint R) ∈ U) : ⊤ ≤ σ ⁻¹ᵁ U := by
  let W : TopologicalSpace.Opens (PrimeSpectrum R) := σ ⁻¹ᵁ U
  have he : W = ⊤ := (IsLocalRing.closedPoint_mem_iff W).mp h
  exact he.ge

/-- Pull a regular section back along an affine point whose image lies in U. -/
def sectionEvaluation {R : CommRingCat.{u}} {X : Scheme.{u}}
    (σ : Spec R ⟶ X) (U : X.Opens) (h : ⊤ ≤ σ ⁻¹ᵁ U) : Γ(X, U) ⟶ R :=
  σ.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

/-- Restriction of an affine point along a ring map respects evaluation. -/
theorem sectionEvaluation_comp {R S : CommRingCat.{u}} {X : Scheme.{u}}
    (ι : R ⟶ S) (σ : Spec R ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ σ ⁻¹ᵁ U) (h' : ⊤ ≤ (Spec.map ι ≫ σ) ⁻¹ᵁ U) :
    sectionEvaluation (Spec.map ι ≫ σ) U h' = sectionEvaluation σ U h ≫ ι := by
  have hcomp : σ.appLE U ⊤ h ≫ (Spec.map ι).appTop =
      (Spec.map ι ≫ σ).appLE U ⊤ h' := by
    have he := Scheme.Hom.appLE_comp_appLE (Spec.map ι) σ U ⊤ ⊤ h le_rfl
    have ht : (Spec.map ι).appLE ⊤ ⊤ le_rfl = (Spec.map ι).appTop :=
      (Spec.map ι).appLE_eq_app (U := ⊤)
    rw [ht] at he
    exact he
  unfold sectionEvaluation
  rw [← hcomp, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The field point obtained by restricting a section over a subring. -/
def sectionFieldPoint {O : Subring k} (σ : Spec (CommRingCat.of O) ⟶ X) :
    Spec (CommRingCat.of k) ⟶ X :=
  Spec.map (CommRingCat.ofHom O.subtype) ≫ σ

/-- The valuative criterion produces the section required by the chart
construction. The algebra structure is the inclusion of the valuation
subring into its fraction field. -/
theorem proper_extension {Y : Scheme.{u}} (π : X ⟶ Y) [IsProper π]
    (O : Subring k) [ValuationRing O] [Algebra O k] [IsFractionRing O k]
    (hincl : algebraMap O k = O.subtype)
    (x : Spec (CommRingCat.of k) ⟶ X) (base : Spec (CommRingCat.of O) ⟶ Y)
    (comm : x ≫ π = Spec.map (CommRingCat.ofHom O.subtype) ≫ base) :
    ∃ σ : Spec (CommRingCat.of O) ⟶ X, sectionFieldPoint σ = x ∧ σ ≫ π = base := by
  have hc : (@UniversallyClosed : MorphismProperty Scheme.{u}) π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have he : ValuativeCriterion.Existence π := hc.1
  rw [← hincl] at comm
  obtain ⟨σ, hσ, hb⟩ :=
    (he { R := O, K := k, i₁ := x, i₂ := base, commSq := ⟨comm⟩ }).exists_lift
  refine ⟨σ, ?_, hb⟩
  unfold sectionFieldPoint
  rw [← hincl]
  exact hσ

theorem sectionFieldPoint_mem {O : Subring k} (σ : Spec (CommRingCat.of O) ⟶ X)
    {U : X.Opens} (h : ⊤ ≤ σ ⁻¹ᵁ U) : ⊤ ≤ sectionFieldPoint σ ⁻¹ᵁ U := by
  intro x _
  exact h (show Spec.map (CommRingCat.ofHom O.subtype) x ∈
    (⊤ : (Spec (CommRingCat.of O)).Opens) from trivial)

/-- Every regular section takes an integral value on the generic point
of a section landing in the given open. -/
theorem sectionEvaluation_integral {O : Subring k} (σ : Spec (CommRingCat.of O) ⟶ X)
    {U : X.Opens} (h : ⊤ ≤ σ ⁻¹ᵁ U) (hf : ⊤ ≤ sectionFieldPoint σ ⁻¹ᵁ U)
    (r : Γ(X, U)) : sectionEvaluation (sectionFieldPoint σ) U hf r ∈ O := by
  unfold sectionFieldPoint
  rw [sectionEvaluation_comp (CommRingCat.ofHom O.subtype) σ U h hf]
  exact (sectionEvaluation σ U h r).property

/-- A genuine scheme model gives the local arithmetic data used in the
height comparison. No condition on integral values of the given field
functions is required. The functions are identified with regular sections
only after restriction to the field. -/
def IntegralChartModel.ofSections {P A I D : Type*}
    (admissible : P → Prop) (abv : k →*₀ ℝ)
    (unitValue : P → A → I → k) (ratio : P → A → D → k)
    (O : Subring k) [IsLocalRing O] (bounded : ∀ x ∈ O, 0 ≤ abv x ∧ abv x ≤ 1)
    (σ : P → (Spec (CommRingCat.of O) ⟶ X))
    (U : A → X.Opens) (cover : ∀ z : X, ∃ a, z ∈ U a)
    (units : ∀ a, I → (Γ(X, U a))ˣ) (ratios : ∀ a, D → Γ(X, U a))
    (hunit : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ sectionFieldPoint (σ p) ⁻¹ᵁ U a),
      ∀ i, unitValue p a i = sectionEvaluation (sectionFieldPoint (σ p)) (U a) hf (units a i))
    (hratio : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ sectionFieldPoint (σ p) ⁻¹ᵁ U a),
      ∀ j, ratio p a j = sectionEvaluation (sectionFieldPoint (σ p)) (U a) hf (ratios a j)) :
    IntegralChartModel admissible abv unitValue ratio where
  special := X
  reducePoint p := σ p (IsLocalRing.closedPoint O)
  chart a := (U a : Set X)
  cover := cover
  integers := O
  bounded := bounded
  units := by
    intro p hp a ha i
    have h := section_over_local_ring (σ p) (U a) ha
    have hf := sectionFieldPoint_mem (σ p) h
    rw [hunit p hp a hf i]
    refine ⟨sectionEvaluation_integral (σ p) h hf _, _,
      sectionEvaluation_integral (σ p) h hf (↑((units a i)⁻¹)), ?_⟩
    rw [← map_mul, Units.mul_inv, map_one]
  ratios := by
    intro p hp a ha j
    have h := section_over_local_ring (σ p) (U a) ha
    have hf := sectionFieldPoint_mem (σ p) h
    rw [hratio p hp a hf j]
    exact sectionEvaluation_integral (σ p) h hf _

/-- Geometric inputs at a place of good reduction. Values in the field are
compared with the generic fibre, before any integrality assertion is made. -/
structure SpreadData {P A I D : Type*} (admissible : P → Prop) (abv : k →*₀ ℝ)
    (unitValue : P → A → I → k) (ratio : P → A → D → k) where
  O : Subring k
  localRing : IsLocalRing O
  bounded : ∀ x ∈ O, 0 ≤ abv x ∧ abv x ≤ 1
  model : Scheme.{u}
  sections : P → (Spec (CommRingCat.of O) ⟶ model)
  opens : A → model.Opens
  cover : ∀ z : model, ∃ a, z ∈ opens a
  units : ∀ a, I → (Γ(model, opens a))ˣ
  ratios : ∀ a, D → Γ(model, opens a)
  unit_eq : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ sectionFieldPoint (sections p) ⁻¹ᵁ opens a),
    ∀ i, unitValue p a i =
      sectionEvaluation (sectionFieldPoint (sections p)) (opens a) hf (units a i)
  ratio_eq : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ sectionFieldPoint (sections p) ⁻¹ᵁ opens a),
    ∀ j, ratio p a j =
      sectionEvaluation (sectionFieldPoint (sections p)) (opens a) hf (ratios a j)

/-- Build the extension data from a proper model and points on its generic
fibre. In particular the chart identities only mention the original points. -/
def SpreadData.ofProper {P A I D : Type*} {Y : Scheme.{u}}
    (admissible : P → Prop) (abv : k →*₀ ℝ)
    (unitValue : P → A → I → k) (ratio : P → A → D → k)
    (π : X ⟶ Y) [IsProper π]
    (O : Subring k) [ValuationRing O] [Algebra O k] [IsFractionRing O k]
    (hincl : algebraMap O k = O.subtype)
    (bounded : ∀ x ∈ O, 0 ≤ abv x ∧ abv x ≤ 1)
    (x : P → (Spec (CommRingCat.of k) ⟶ X)) (base : Spec (CommRingCat.of O) ⟶ Y)
    (comm : ∀ p, x p ≫ π = Spec.map (CommRingCat.ofHom O.subtype) ≫ base)
    (U : A → X.Opens) (cover : ∀ z : X, ∃ a, z ∈ U a)
    (units : ∀ a, I → (Γ(X, U a))ˣ) (ratios : ∀ a, D → Γ(X, U a))
    (hunit : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ x p ⁻¹ᵁ U a),
      ∀ i, unitValue p a i = sectionEvaluation (x p) (U a) hf (units a i))
    (hratio : ∀ p, admissible p → ∀ a (hf : ⊤ ≤ x p ⁻¹ᵁ U a),
      ∀ j, ratio p a j = sectionEvaluation (x p) (U a) hf (ratios a j)) :
    SpreadData admissible abv unitValue ratio := by
  have lifts := fun p => proper_extension π O hincl (x p) base (comm p)
  let σ := fun p => Classical.choose (lifts p)
  have hσ (p : P) : sectionFieldPoint (σ p) = x p :=
    (Classical.choose_spec (lifts p)).1
  refine ⟨O, inferInstance, bounded, X, σ, U, cover, units, ratios, ?_, ?_⟩
  · intro p hp a
    rw [hσ p]
    exact hunit p hp a
  · intro p hp a
    rw [hσ p]
    exact hratio p hp a

/-- Pass from geometric spreading data to the domain of the local estimate. -/
def SpreadData.toIntegralChartModel {P A I D : Type*}
    {admissible : P → Prop} {abv : k →*₀ ℝ}
    {unitValue : P → A → I → k} {ratio : P → A → D → k}
    (data : SpreadData admissible abv unitValue ratio) :
    IntegralChartModel admissible abv unitValue ratio := by
  letI : IsLocalRing data.O := data.localRing
  exact IntegralChartModel.ofSections admissible abv unitValue ratio data.O data.bounded
    data.sections data.opens data.cover data.units data.ratios data.unit_eq data.ratio_eq

end

end Q473.Height
