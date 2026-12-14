import Q473.Variety.Points

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety

/-- Any field-valued point lies in a single affine chart. -/
theorem affine_factor {F : Type} [Field F] {X : Scheme}
    (x : Spec (.of F) ⟶ X) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ X) (_ : IsOpenImmersion j)
        (f : R ⟶ CommRingCat.of F), x = Spec.map f ≫ j := by
  obtain ⟨R, j, hj, y, hy⟩ := Scheme.exists_Spec_apply_eq (x default)
  have h : Set.range x ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    exact ⟨y, by rw [Subsingleton.elim t default]; exact hy⟩
  let v := IsOpenImmersion.lift j x h
  refine ⟨R, j, hj, Spec.preimage v, ?_⟩
  rw [Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac j x h).symm

namespace AbelianVariety
variable {K : Type} [Field K]

structure Chart (A : AbelianVariety K) (x : A.Points) where
  R : Type
  [ring : CommRing R]
  f : R →+* AlgebraicClosure K
  j : Spec (.of R) ⟶ A.obj.left
  [openImmersion : IsOpenImmersion j]
  heq : (show geometricSpec K ⟶ A.obj from x).left = Spec.map (CommRingCat.ofHom f) ≫ j

attribute [instance] Chart.ring Chart.openImmersion

theorem Chart.hj {A : AbelianVariety K} {x : A.Points} (c : Chart A x) : Mono c.j :=
  inferInstance

theorem has_chart (A : AbelianVariety K) (x : A.Points) : Nonempty (Chart A x) := by
  obtain ⟨R, j, hj, f, heq⟩ := affine_factor (show geometricSpec K ⟶ A.obj from x).left
  exact ⟨{ R := R, f := f.hom, j := j, openImmersion := hj, heq := heq }⟩

theorem Chart.smul_eq_iff {A : AbelianVariety K} {x : A.Points} (c : Chart A x)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (show Field.absoluteGaloisGroup K from σ) • x = x ↔ ∀ r : c.R, σ (c.f r) = c.f r := by
  have key : (show Field.absoluteGaloisGroup K from σ) • x = x ↔
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫
        (show geometricSpec K ⟶ A.obj from x).left =
        (show geometricSpec K ⟶ A.obj from x).left := by
    constructor
    · intro h
      exact congrArg (fun v : geometricSpec K ⟶ A.obj => v.left) h
    · intro h
      change (specAction (K := K) σ ≫ (show geometricSpec K ⟶ A.obj from x)) =
        (show geometricSpec K ⟶ A.obj from x)
      ext1
      exact h
  rw [key, c.heq, ← Category.assoc, cancel_mono, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h r
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r
  · intro h
    exact CommRingCat.hom_ext (RingHom.ext h)

end AbelianVariety
end Q473.Variety
