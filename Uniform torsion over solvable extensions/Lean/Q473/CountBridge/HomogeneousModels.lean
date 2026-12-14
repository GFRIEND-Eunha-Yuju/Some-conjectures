import Q473.CountBridge.QuotientCharts

noncomputable section
namespace Q473.CountBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473.Height
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

/-- Presentation of a smooth projective variety of general type by the
homogeneous ideal of a closed embedding, with growth on that model. -/
def HomogeneousModels : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (x : X ⟶ ptSpec k),
    SmoothGeneralType x → ClosedProjective x →
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
      (I : Ideal (MvPolynomial D k)) (_ : GradedRing (quotientPieces I))
      (z : Proj (quotientPieces I) ⟶ ptSpec k) (e : X ≅ Proj (quotientPieces I)),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k) ∧
      CorrectScalars I z ∧ e.hom ≫ z = x ∧ SmoothGeneralType z

theorem homogeneous_height_model (models : HomogeneousModels) (charts : QuotientCharts)
    {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (x : X ⟶ ptSpec k)
    (g : SmoothGeneralType x) (hp : ClosedProjective x) :
    ∃ (Y : Scheme.{0}) (y : Y ⟶ ptSpec k) (e : X ≅ Y),
      e.hom ≫ y = x ∧ schemeHeightTarget _ Y y := by
  obtain ⟨D, df, dn, I, grading, z, e, hI, scalars, he, gz⟩ := models x g hp
  let : Fintype D := df
  let : Nonempty D := dn
  let : GradedRing (quotientPieces I) := grading
  let : IsIntegral _ := gz.integral
  exact ⟨_, z, e, he, schemeHeight_of_generalType z gz
    (charts I z hI gz.smooth gz.positive scalars)⟩

theorem weakLang_of_homogeneous_models
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (models : HomogeneousModels) (charts : QuotientCharts) : WeakLang := by
  intro k _ _ X x _ hp g
  obtain ⟨Y, y, e, he, h⟩ := homogeneous_height_model models charts x g hp
  exact fun hd => langFor_schemeHeight external y h ((dense_sections_iso x y e he).mp hd)

/-- An isomorphic model suffices as the target of the dominant map. -/
def HasHeightModel (S Z : Scheme.{0}) (z : Z ⟶ S) : Prop :=
  ∃ (Y : Scheme.{0}) (y : Y ⟶ S) (e : Z ≅ Y),
    e.hom ≫ y = z ∧ schemeHeightTarget S Y y

variable {k : Type} [Field k] [NumberField k] {X B : Scheme.{0}}
  {x : X ⟶ B} {β : B ⟶ ptSpec k}

theorem powerMap_change_target (m : PowerMap x β HasHeightModel) :
    Nonempty (PowerMap x β schemeHeightTarget) := by
  let := m.field
  let := m.alg
  obtain ⟨Y, y, e, he, h⟩ := m.ok
  have := m.dominant
  refine ⟨⟨m.n, m.L, m.field, m.alg, m.finite, Y, m.U, y, h, m.i, m.openImm,
    m.p ≫ e.hom, ?_, ?_⟩⟩
  · infer_instance
  · rw [Category.assoc, he, m.commutes]

theorem ProjectiveSpread.toPowerMap {n : ℕ} (M : ProjectiveSpread (base x n ≫ β))
    (models : HomogeneousModels) (charts : QuotientCharts) :
    Nonempty (PowerMap x β schemeHeightTarget) := by
  let := M.ring
  let := M.domain
  let := M.alg
  let := M.finiteType
  suffices hs : Nonempty (PowerMap x β HasHeightModel) from
    hs.elim powerMap_change_target
  apply powerMap_of_open_spread n (fun _ : Unit => M.a) (fun _ => M.ne) M.z M.i
    M.openImm M.p M.commutes M.V M.openImage M.image M.W M.openBase M.nonempty M.meets
  intro L _ _ _ φ hφ
  let : NumberField L := NumberField.of_module_finite k L
  obtain ⟨g, hp⟩ := M.fibers L φ (hφ ())
  let : IsIntegral _ := g.integral
  exact ⟨inferInstance, homogeneous_height_model models charts _ g hp⟩

theorem power_from_homogeneous_models
    (ab : AbramovichInput k) (sp : GeometricSpread k)
    (models : HomogeneousModels) (charts : QuotientCharts) :
    FiberPowerInput k generalTypeTest schemeHeightTarget := by
  intro U T f t hu ht hs hi e he hr hg h
  let : IsIntegral T := genericBase_integral t
  have F := genericFiber_properties f t e he h
  have hgt : GeneralType (pullback.snd f (geometricGenericPoint T)) :=
    F.eligible F.integral F.locallyFiniteType F.quasiCompact F.separated F.positive
  obtain ⟨n, alg, hcomplex⟩ := ab U T f t hu ht hs hi e he hr hg hgt
  have : Smooth f := SmoothOfRelativeDimension.smooth e f
  obtain ⟨M⟩ := sp _ (base f n ≫ t) inferInstance inferInstance inferInstance hcomplex
  exact M.toPowerMap models charts

end Q473.CountBridge
