import Q473.DepthBridge.ChangeEnds
import Q473.Variety.ClosureChange

/-! Comparison of fixed endomorphism rings across an intermediate field. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge

private def conjugateOrders {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (R : Subring (AddMonoid.End X)) (S : Subring (AddMonoid.End Y))
    (forward : ∀ r : R, e.toAddMonoidHom.comp
      (r.val.comp e.symm.toAddMonoidHom) ∈ S)
    (backward : ∀ s : S, e.symm.toAddMonoidHom.comp
      (s.val.comp e.toAddMonoidHom) ∈ R) : R ≃+* S where
  toFun r := ⟨_, forward r⟩
  invFun s := ⟨_, backward s⟩
  left_inv r := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change e.symm (e (r.val (e.symm (e x)))) = r.val x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    change e (e.symm (s.val (e (e.symm y)))) = s.val y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_add' r s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    exact e.map_add (r.val (e.symm y)) (s.val (e.symm y))
  map_mul' r s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    change e (r.val (s.val (e.symm y))) = e (r.val (e.symm (e (s.val (e.symm y)))))
    rw [e.symm_apply_apply]

variable {K L : Type} [Field K] [Field L] {A : AbelianVariety K}

section Geometric

variable {f : Spec (.of L) ⟶ Spec (.of K)} (B : PullbackModel A f)
    (e : geometricSpec K ≅ (Over.map f).obj (geometricSpec L))

/-- Restrict a geometric natural transformation to tests over the extension.
The structure map of the test is transported to the original geometric point. -/
theorem PullbackModel.geometric_symm (r : ↥(geometricEndRing A)) :
    (B.geometricPoints e).symm.toAddMonoidHom.comp
      (r.val.comp (B.geometricPoints e).toAddMonoidHom) ∈ geometricEndRing B.variety := by
  obtain ⟨R, hr⟩ := r.property
  let a (T : Over (Spec (.of L))) (p : T ⟶ geometricSpec L) :
      AddMonoid.End (B.variety.sections T) :=
    (B.eval T).symm.toAddMonoidHom.comp
      ((R.app _ ((Over.map f).map p ≫ e.inv)).comp (B.eval T).toAddMonoidHom)
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro S T v p x
    apply (B.eval S).injective
    change B.eval S ((B.eval S).symm (R.app _ ((Over.map f).map (v ≫ p) ≫ e.inv)
      (B.eval S (B.variety.restrict v x)))) =
        B.eval S (B.variety.restrict v ((B.eval T).symm
          (R.app _ ((Over.map f).map p ≫ e.inv) (B.eval T x))))
    erw [AddEquiv.apply_symm_apply, B.natural, B.natural, AddEquiv.apply_symm_apply,
      Functor.map_comp, Category.assoc]
    exact R.natural _ _ _
  · apply AddMonoidHom.ext
    intro x
    change (B.eval _).symm (R.app _ ((Over.map f).map (𝟙 (geometricSpec L)) ≫ e.inv)
        (B.eval _ x)) =
      (B.eval _).symm (A.restrict e.inv (r.val (A.restrict e.hom (B.eval _ x))))
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    have h := R.natural e.inv (𝟙 _) (A.restrict e.hom (B.eval _ x))
    rw [Category.comp_id, ← A.restrict_comp, e.inv_hom_id, A.restrict_id, hr] at h
    exact congrArg (B.eval _).symm h

def geometricChangeEquiv :
    ↥(geometricEndRing B.variety) ≃+* ↥(geometricEndRing A) :=
  conjugateOrders (B.geometricPoints e) _ _ (B.geometric e) (B.geometric_symm e)

end Geometric

variable (F : IntermediateField K (AlgebraicClosure K))

/-- Every automorphism fixing the intermediate field acts through the
absolute Galois group of that field under the chosen closure isomorphism. -/
private theorem action_of_fixing (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hτ : τ ∈ F.fixingSubgroup) :
    ∃ σ : Field.absoluteGaloisGroup ↥F,
      (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
        specAction (show Field.absoluteGaloisGroup K from τ) ≫ (closureIso F).hom := by
  let : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top F⟩⟩
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  let u : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K :=
    { τ.toRingEquiv with commutes' := fun x =>
        (IntermediateField.mem_fixingSubgroup_iff F τ).mp hτ x.val x.property }
  let s := e.trans (u.trans e.symm)
  refine ⟨s, ?_⟩
  ext1
  change Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom s.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact e.apply_symm_apply (u (e z))

variable (B : PullbackModel A (baseSpecMap F))

private theorem points_action
    (σ : Field.absoluteGaloisGroup ↥F) (τ : Field.absoluteGaloisGroup K)
    (he : (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
      specAction τ ≫ (closureIso F).hom) (x : B.variety.Points) :
    B.geometricPoints (closureIso F) (σ • x) =
      τ • B.geometricPoints (closureIso F) x := by
  change A.restrict (closureIso F).hom
    (B.eval _ (B.variety.restrict (specAction σ) x)) =
      A.restrict (specAction τ) (A.restrict (closureIso F).hom (B.eval _ x))
  erw [B.natural, ← A.restrict_comp, ← A.restrict_comp, he]
  rfl

/-- Conjugation on geometric points identifies fixed endomorphisms for the
new ground field with those fixed by its subgroup in the original closure. -/
def fixedChangeEquiv : ↥(fixedEndRing B.variety ⊥) ≃+* ↥(fixedEndRing A F) := by
  let e := B.geometricPoints (closureIso F)
  refine conjugateOrders e _ _ ?_ ?_
  · intro r
    refine ⟨B.geometric (closureIso F) ⟨r.val, r.property.1⟩, ?_⟩
    intro τ hτ y
    obtain ⟨σ, he⟩ := action_of_fixing F τ hτ
    have hs := points_action F B σ τ he
    have hσ := r.property.2 σ (by
      rw [IntermediateField.fixingSubgroup_bot]
      exact Subgroup.mem_top _)
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (r.val (e.symm ((show Field.absoluteGaloisGroup K from τ) • e x))) =
      (show Field.absoluteGaloisGroup K from τ) • e (r.val (e.symm (e x)))
    erw [← hs x, e.symm_apply_apply, e.symm_apply_apply, hσ, hs]
  · intro r
    refine ⟨B.geometric_symm (closureIso F) ⟨r.val, r.property.1⟩, ?_⟩
    intro σ _ x
    obtain ⟨τ, hτ, he⟩ := closureIso_action F σ
    have hs := points_action F B σ τ he
    change e.symm (r.val (e ((show Field.absoluteGaloisGroup ↥F from σ) • x))) =
      (show Field.absoluteGaloisGroup ↥F from σ) • e.symm (r.val (e x))
    apply e.injective
    erw [e.apply_symm_apply, hs, hs, e.apply_symm_apply]
    exact r.property.2 τ hτ _

theorem fixedChangeEquiv_apply (r : ↥(fixedEndRing B.variety ⊥)) (x : B.variety.Points) :
    (fixedChangeEquiv F B r).val (B.geometricPoints (closureIso F) x) =
      B.geometricPoints (closureIso F) (r.val x) :=
  congrArg (fun y => B.geometricPoints (closureIso F) (r.val y))
    ((B.geometricPoints (closureIso F)).symm_apply_apply x)

end Q473.DepthBridge
