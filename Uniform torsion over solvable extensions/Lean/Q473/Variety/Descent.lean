import Q473.Variety.Chart
import Q473.Variety.Complex

/-! Descent of geometric points to intermediate fields. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Variety.AbelianVariety

variable {K : Type} [Field K]

/-- The spectrum of the intermediate field, as a scheme over the ground field. -/
def fieldSpec (E : IntermediateField K (AlgebraicClosure K)) : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E)))

/-- The geometric point induced by the given inclusion of the intermediate field. -/
def fieldSpecMap (E : IntermediateField K (AlgebraicClosure K)) :
    geometricSpec K ⟶ fieldSpec E :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure K)))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    refine (Spec.map_comp _ _).symm.trans ?_
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact (IsScalarTower.algebraMap_apply K E (AlgebraicClosure K) t).symm)

theorem specAction_fieldSpecMap (E : IntermediateField K (AlgebraicClosure K))
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (hσ : σ ∈ E.fixingSubgroup) :
    specAction (show Field.absoluteGaloisGroup K from σ) ≫ fieldSpecMap E =
      fieldSpecMap E := by
  ext1
  change Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure K))) =
    Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure K)))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ t.val t.property

variable (A : AbelianVariety K)

/-- Actual points on the spectrum of the intermediate field. -/
abbrev fieldPoints (E : IntermediateField K (AlgebraicClosure K)) :=
  A.sections (fieldSpec E)

/-- Base extension of a point to the chosen algebraic closure. -/
def toGeometric (E : IntermediateField K (AlgebraicClosure K)) :
    A.fieldPoints E →+ A.Points :=
  A.restrict (fieldSpecMap E)

theorem toGeometric_injective (E : IntermediateField K (AlgebraicClosure K)) :
    Function.Injective (A.toGeometric E) := by
  intro x y h
  change (show fieldSpec E ⟶ A.obj from x) = (show fieldSpec E ⟶ A.obj from y)
  ext1
  apply field_extension_cancel (algebraMap E (AlgebraicClosure K))
  exact congrArg (fun v : geometricSpec K ⟶ A.obj => v.left) h

theorem smul_toGeometric (E : IntermediateField K (AlgebraicClosure K))
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (hσ : σ ∈ E.fixingSubgroup)
    (y : A.fieldPoints E) :
    (show Field.absoluteGaloisGroup K from σ) • A.toGeometric E y = A.toGeometric E y := by
  rw [smul_def, toGeometric, ← restrict_comp, specAction_fieldSpecMap E σ hσ]

/-- An affine factorization descends if every coordinate has value in the small field.
The structural triangle descends by cancellation after field extension. -/
theorem mem_range_toGeometric_of_chart (E : IntermediateField K (AlgebraicClosure K))
    (x : A.Points) (c : Chart A x) (h : ∀ r : c.R, c.f r ∈ E) :
    x ∈ (A.toGeometric E).range := by
  let g : c.R →+* E :=
    { toFun := fun r => ⟨c.f r, h r⟩
      map_zero' := Subtype.ext (map_zero c.f)
      map_one' := Subtype.ext (map_one c.f)
      map_add' := fun r s => Subtype.ext (map_add c.f r s)
      map_mul' := fun r s => Subtype.ext (map_mul c.f r s) }
  let y : (fieldSpec E).left ⟶ A.obj.left := Spec.map (CommRingCat.ofHom g) ≫ c.j
  have hy : (fieldSpecMap E).left ≫ y = (show geometricSpec K ⟶ A.obj from x).left := by
    change Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure K))) ≫
      (Spec.map (CommRingCat.ofHom g) ≫ c.j) = _
    rw [c.heq, ← Category.assoc, ← Spec.map_comp] <;> rfl
  have hw : y ≫ A.obj.hom = (fieldSpec E).hom := by
    apply field_extension_cancel (algebraMap E (AlgebraicClosure K))
    change (fieldSpecMap E).left ≫ y ≫ A.obj.hom =
      (fieldSpecMap E).left ≫ (fieldSpec E).hom
    exact (Category.assoc (fieldSpecMap E).left y A.obj.hom).symm.trans
      ((congrArg (fun z : (geometricSpec K).left ⟶ A.obj.left => z ≫ A.obj.hom) hy).trans
        ((Over.w (show geometricSpec K ⟶ A.obj from x)).trans (Over.w (fieldSpecMap E)).symm))
  let p : fieldSpec E ⟶ A.obj := Over.homMk y hw
  refine ⟨p, ?_⟩
  change fieldSpecMap E ≫ p = (show geometricSpec K ⟶ A.obj from x)
  ext1
  exact hy

/-- The fixed-field statement applies to every subgroup, including nonclosed subgroups. -/
theorem mem_range_toGeometric_fixedField_iff
    (H : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) (x : A.Points) :
    x ∈ (A.toGeometric (IntermediateField.fixedField H)).range ↔
      ∀ σ ∈ H, (show Field.absoluteGaloisGroup K from σ) • x = x := by
  constructor
  · rintro ⟨y, rfl⟩ σ hσ
    exact A.smul_toGeometric _ σ
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup H
        (IntermediateField.fixedField H)).mp le_rfl hσ) y
  · intro hx
    obtain ⟨c⟩ := has_chart A x
    apply A.mem_range_toGeometric_of_chart _ x c
    intro r
    rw [IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => (c.smul_eq_iff σ).mp (hx σ hσ) r

/-- In characteristic zero the fixed field of the fixing subgroup recovers the field. -/
theorem mem_range_toGeometric_iff [CharZero K]
    (E : IntermediateField K (AlgebraicClosure K)) (x : A.Points) :
    x ∈ (A.toGeometric E).range ↔
      ∀ σ ∈ E.fixingSubgroup, (show Field.absoluteGaloisGroup K from σ) • x = x := by
  exact (iff_of_eq (congrArg
    (fun F : IntermediateField K (AlgebraicClosure K) => x ∈ (A.toGeometric F).range)
    (InfiniteGalois.fixedField_fixingSubgroup E).symm)).trans
      (A.mem_range_toGeometric_fixedField_iff E.fixingSubgroup x)

end Q473.Variety.AbelianVariety
