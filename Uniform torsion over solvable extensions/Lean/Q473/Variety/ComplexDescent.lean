import Q473.Variety.Complex

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
variable {K : Type} [Field K] (A : AbelianVariety K)

theorem complex_descent_of_coordinates (ι : AlgebraicClosure K →+* ℂ)
    (x : A.ComplexPoints ι)
    (R : CommRingCat) (j : Spec R ⟶ A.obj.left)
    (f : R ⟶ CommRingCat.of ℂ)
    (he : (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from x).left = Spec.map f ≫ j)
    (h : ∀ r : R, f.hom r ∈ Set.range ι) : ∃ y : A.Points, A.toComplex ι y = x := by
  choose g hg using h
  let φ : R →+* AlgebraicClosure K :=
    { toFun := g
      map_one' := ι.injective (by rw [hg, map_one, map_one])
      map_zero' := ι.injective (by rw [hg, map_zero, map_zero])
      map_add' := fun r s => ι.injective (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun r s => ι.injective (by rw [hg, map_mul, map_mul, hg, hg]) }
  let y := Spec.map (CommRingCat.ofHom φ) ≫ j
  have eq : CommRingCat.ofHom φ ≫ CommRingCat.ofHom ι = f :=
    CommRingCat.hom_ext (RingHom.ext hg)
  have hy : Spec.map (CommRingCat.ofHom ι) ≫ y =
      (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
        A.obj from x).left := by
    unfold y
    rw [← Category.assoc, ← Spec.map_comp, eq, he]
  have hw : y ≫ A.obj.hom = (geometricSpec K).hom := by
    apply field_extension_cancel ι
    rw [← Category.assoc, hy]
    exact (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from x).w
  let p : geometricSpec K ⟶ A.obj := Over.homMk y hw
  refine ⟨p, ?_⟩
  change (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from A.toComplex ι p) = (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫
        (geometricSpec K).hom) ⟶ A.obj from x)
  ext1
  exact hy

end Q473.Variety.AbelianVariety
