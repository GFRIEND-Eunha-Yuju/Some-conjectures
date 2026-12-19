import TestCone55Forms
import TestCone55Models
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Branch ComplexFibre Divisorial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 5000

section Pull
variable {X Y : ComplexVariety} (e : X.scheme.functionField ≃ₐ[ℂ] Y.scheme.functionField)

lemma pull_top {d : ℕ} (t : Fin d → X.scheme.functionField) :
    fieldPullback e d (topWedge X t) = topWedge Y (e ∘ t) := by
  let : Algebra X.scheme.functionField Y.scheme.functionField := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower ℂ X.scheme.functionField Y.scheme.functionField :=
    IsScalarTower.of_algebraMap_eq' (by ext z; exact (e.commutes z).symm)
  unfold fieldPullback topWedge
  rw [pull_wedge]
  congr 1
  exact funext fun i ↦ KaehlerDifferential.map_D ℂ ℂ _ _ (t i)

lemma pull_zero {d : ℕ} : fieldPullback e d 0 = 0 := by
  unfold fieldPullback
  exact map_zero _

lemma pull_top_ne {d : ℕ} (t : Fin d → X.scheme.functionField) (ht : topWedge X t ≠ 0) :
    topWedge Y (e ∘ t) ≠ 0 := by
  intro h
  have he := pull_top (X := Y) (Y := X) e.symm (e ∘ t)
  rw [h,pull_zero] at he
  exact ht (by simpa [Function.comp_def] using he.symm)
end Pull

variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D)

def coords : Fin 3 → X.scheme.functionField := fun j ↦ X.scheme.atGen (Glue.ordered p j)
def discr : X.scheme.functionField := X.scheme.atGen (delta p)

lemma coords_stalk (x : X.scheme) :
    (algebraMap (X.scheme.presheaf.stalk x) X.scheme.functionField ∘
      (fun j ↦ Glue.ordered p j x)) = coords X p := by
  funext i
  fin_cases i <;> exact (p ≫ Resolution.ComplexCharts.base).toFn_spOs x _

lemma discr_stalk (x : X.scheme) :
    algebraMap (X.scheme.presheaf.stalk x) X.scheme.functionField (delta p x) = discr X p :=
  (p ≫ Resolution.ComplexCharts.base).toFn_spOs x _

lemma coords_pull (Y : BirationalModel X) :
    Y.fieldEquiv ∘ coords X p = coords Y.variety (Y.morphism ≫ p) := by
  have he : ⇑Y.fieldEquiv = ⇑Y.morphism.mapFn :=
    DFunLike.congr_fun (Y.induced.trans (field_eq _)) |> fun h ↦ funext h
  rw [he]
  funext i
  unfold coords Glue.ordered
  rw [Category.assoc]
  fin_cases i <;> exact (Y.morphism.spFn_comp (p ≫ Resolution.ComplexCharts.base) _).symm

lemma discr_pull (Y : BirationalModel X) :
    functionFieldPullback Y.morphism (discr X p) = discr Y.variety (Y.morphism ≫ p) := by
  rw [field_eq]
  unfold discr delta
  rw [Category.assoc]
  exact (Y.morphism.spFn_comp (p ≫ Resolution.ComplexCharts.base) _).symm

/-- The coefficients here are for ordinary rational top forms in the
independent OAI divisor API. The bicanonical order is compared, not assumed. -/
theorem local_order [LocallyOfFiniteType p] (hb : Scheme.BirationalOver p (𝟙 _))
    (hn : X.IsNormal) (e : p ≫ πX = X.structural) (E : PrimeDivisor X.scheme) :
    discr X p ≠ 0 ∧ topWedge X (coords X p) ≠ 0 ∧ ∃ k : ℤ,
    (∀ v : X.scheme.functionFieldˣ, RegularAt X 3 E.1 ((v : X.scheme.functionField) •
      topWedge X (coords X p)) ↔ 0 ≤ X.scheme.ord (v : X.scheme.functionField) E.1 + k) ∧
    normalSquareOrder p hb (normal_model hn) E.1 E.2 = 2*k - X.scheme.ord (discr X p) E.1 := by
  have ha : algebraMap ℂ (X.scheme.presheaf.stalk E.1) = (p ≫ πX).spOs E.1 := by
    rw [e]; exact scalar_eq _ _
  let : Algebra ℂ (X.scheme.Os E.1) := X.stalkComplexAlgebra E.1
  obtain ⟨b,hb',hδ,ho⟩ := kahler_order p hb (normal_model hn) E.1 E.2 ha
  have := hn E.1
  have hw := regular_wedge X E.1 E.2 (fun j ↦ Glue.ordered p j E.1) b hb'
  dsimp only at hw
  rw [coords_stalk] at hw
  refine ⟨?_,hw.1,_,hw.2,?_⟩
  · rw [← discr_stalk X p E.1]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hδ
  · rw [← discr_stalk X p E.1,ord_local X E.1 E.2 hδ]
    exact ho
