import Q473.Division.FieldOrbit
import Q473.Variety.Points

/-! A finite Galois-stable group of geometric points is cut out by a finite
closed subset over the original field. -/
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473.Division

theorem finite_stable_support {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (W : AddSubgroup A.Points) (hf : (W : Set A.Points).Finite)
    (hs : ∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points)) :
    ∃ Z : Set A.obj.left, IsClosed Z ∧ Z.Finite ∧ ∀ x : A.Points,
      (show geometricSpec K ⟶ A.obj from x).left
        (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ Z ↔ x ∈ W := by
  have : IsProper A.obj.hom := A.proper
  have : IsIntegralHom (geometricSpec K).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap K (AlgebraicClosure K)).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have : Finite W := hf.to_subtype
  let p (y : W) : geometricSpec K ⟶ A.obj := y.val
  let support (y : W) := (p y).left (IsLocalRing.closedPoint (AlgebraicClosure K))
  refine ⟨Set.range support, ?_, Set.finite_range support, ?_⟩
  · rw [← Set.iUnion_singleton_eq_range]
    apply isClosed_iUnion_of_finite
    intro y
    have : UniversallyClosed ((p y).left ≫ A.obj.hom) := by
      rw [(p y).w]
      infer_instance
    have : UniversallyClosed (p y).left :=
      UniversallyClosed.of_comp_of_isSeparated (p y).left A.obj.hom
    have hr : Set.range (p y).left = {support y} := by
      have : Nonempty (geometricSpec K).left :=
        ⟨IsLocalRing.closedPoint (AlgebraicClosure K)⟩
      apply Set.range_eq_singleton
      exact fun a => congrArg (p y).left
        (Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) a
          (IsLocalRing.closedPoint (AlgebraicClosure K)))
    rw [← hr]
    exact (p y).left.isClosedMap.isClosed_range
  · intro x
    refine ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rintro ⟨y, he⟩
    let q : geometricSpec K ⟶ A.obj := x
    obtain ⟨s, hsq⟩ := same_point_conjugate (F := K) (L := AlgebraicClosure K)
      A.obj.hom (p y).left q.left (p y).w q.w he
    have e : (show Field.absoluteGaloisGroup K from s) • y.val = x := by
      change (show geometricSpec K ⟶ A.obj from
        (show Field.absoluteGaloisGroup K from s) • y.val) = q
      ext1
      exact hsq
    rw [← e]
    exact hs s y.property

end Q473.Division
