import Q473.Variety.Chart
import Q473.Variety.Complex
import Q473.Main.Fixed

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
open Q473.Main

private theorem finite_range_of_constant_fibres {S T U : Type*} [Finite T]
    (f : S → T) (g : S → U) (h : ∀ x y, f x = f y → g x = g y) :
    (Set.range g).Finite := by
  let choose : Set.range f → S := fun t => Classical.choose t.property
  apply (Set.finite_range (fun t : Set.range f => g (choose t))).subset
  rintro _ ⟨s, rfl⟩
  exact ⟨⟨f s, s, rfl⟩, h _ _ (Classical.choose_spec
    (show ∃ t, f t = f s from ⟨s, rfl⟩))⟩

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Coordinates of a complex torsion point have finite orbit under automorphisms
of the complex field fixing the chosen copy of the algebraic closure. -/
theorem coordinate_orbit_finite (ι : AlgebraicClosure K →+* ℂ) (n : ℕ)
    [Finite ↥(division (A.ComplexPoints ι) n)]
    (x : A.ComplexPoints ι) (hx : n • x = 0)
    (R : CommRingCat) (j : Spec R ⟶ A.obj.left) [Mono j]
    (f : R ⟶ CommRingCat.of ℂ)
    (he : (show Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom) ⟶
      A.obj from x).left = Spec.map f ≫ j) (r : R) :
    (Set.range (fun σ : {σ : ℂ ≃+* ℂ // ∀ a, σ (ι a) = ι a} => σ.val (f.hom r))).Finite := by
  let T := Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom)
  let u (σ : {σ : ℂ ≃+* ℂ // ∀ a, σ (ι a) = ι a}) : T ⟶ T :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.val.toRingHom)) (by
      change Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom =
        Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom
      unfold geometricSpec
      rw [← Category.assoc, ← Spec.map_comp]
      have eq : CommRingCat.ofHom ι ≫ CommRingCat.ofHom σ.val.toRingHom =
          CommRingCat.ofHom ι := CommRingCat.hom_ext (RingHom.ext σ.property)
      rw [eq])
  let orbit (σ : {σ : ℂ ≃+* ℂ // ∀ a, σ (ι a) = ι a}) :
      ↥(division (A.ComplexPoints ι) n) :=
    ⟨A.restrict (u σ) x, by
      change n • A.restrict (u σ) x = 0
      rw [← map_nsmul, hx, map_zero]⟩
  apply finite_range_of_constant_fibres orbit
  intro σ τ h
  have h' := congrArg (fun z : ↥(division (A.ComplexPoints ι) n) =>
    (show T ⟶ A.obj from z.val).left) h
  change Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
    (show T ⟶ A.obj from x).left = Spec.map (CommRingCat.ofHom τ.val.toRingHom) ≫
      (show T ⟶ A.obj from x).left at h'
  rw [he, ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp,
    ← Spec.map_comp, Spec.map_injective.eq_iff] at h'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') r

end Q473.Variety.AbelianVariety
