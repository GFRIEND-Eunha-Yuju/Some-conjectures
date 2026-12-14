import Q473.Variety.Chart
import Q473.Variety.Complex
import Q473.Main.Fixed

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety.AbelianVariety
open Q473.Main

private theorem finite_range_of_fibre_action {S T U : Type*} [Finite T]
    (f : S → T) (g : S → U) (h : ∀ x y, f x = f y → g x = g y) :
    (Set.range g).Finite := by
  let choose : Set.range f → S := fun t => Classical.choose t.property
  apply (Set.finite_range (fun t : Set.range f => g (choose t))).subset
  rintro _ ⟨s, rfl⟩
  exact ⟨⟨f s, s, rfl⟩, h _ _ (Classical.choose_spec
    (show ∃ t, f t = f s from ⟨s, rfl⟩))⟩

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Coordinates of a division point have finite orbit under automorphisms
of the complex field fixing the chosen copy of the algebraic closure. -/
theorem division_point_orbit_finite (ι : AlgebraicClosure K →+* ℂ) (n : ℕ)
    [Finite ↥(division (A.ComplexPoints ι) n)]
    (x : A.ComplexPoints ι) (y : A.Points) (hx : n • x = A.toComplex ι y)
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
  let v : T ⟶ geometricSpec K := Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl
  have uv : ∀ σ, u σ ≫ v = v := by
    intro σ
    ext1
    change Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom ι) =
      Spec.map (CommRingCat.ofHom ι)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext σ.property)
  let orbit (σ : {σ : ℂ ≃+* ℂ // ∀ a, σ (ι a) = ι a}) :
      ↥(division (A.ComplexPoints ι) n) :=
    ⟨A.restrict (u σ) x - x, by
      change n • (A.restrict (u σ) x - x) = 0
      rw [smul_sub, ← map_nsmul, hx]
      change A.restrict (u σ) (A.restrict v y) - A.restrict v y = 0
      rw [← restrict_comp, uv, sub_self]⟩
  apply finite_range_of_fibre_action orbit
  intro σ τ h
  have e : A.restrict (u σ) x - x = A.restrict (u τ) x - x := congrArg Subtype.val h
  have h' := congrArg (fun z : A.ComplexPoints ι =>
    (show T ⟶ A.obj from z).left) (sub_left_inj.mp e)
  change Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
    (show T ⟶ A.obj from x).left = Spec.map (CommRingCat.ofHom τ.val.toRingHom) ≫
      (show T ⟶ A.obj from x).left at h'
  rw [he, ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp,
    ← Spec.map_comp, Spec.map_injective.eq_iff] at h'
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') r

end Q473.Variety.AbelianVariety
