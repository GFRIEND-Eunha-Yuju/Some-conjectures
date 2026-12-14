import Q473.Variety.Points

/-! Field extension on points of a represented commutative group functor. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Variety

/-- An extension of the residue field detects equality of points, even for
a non-affine target. Both points factor through a single affine open. -/
theorem field_extension_cancel {F L : Type} [Field F] [Field L] {X : Scheme}
    (ι : F →+* L) (f g : Spec (.of F) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom ι) ≫ f = Spec.map (CommRingCat.ofHom ι) ≫ g) :
    f = g := by
  let t : Spec (.of F) := Spec.map (CommRingCat.ofHom ι) (default : Spec (.of L))
  have he : f t = g t :=
    congrArg (fun v : Spec (.of L) ⟶ X => v default) h
  obtain ⟨R, j, hj, y, hy⟩ := Scheme.exists_Spec_apply_eq (f t)
  have hf : Set.range f ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ⟨y, by rw [Subsingleton.elim x t]; exact hy⟩
  have hg : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ⟨y, by rw [Subsingleton.elim x t, ← he]; exact hy⟩
  let a := Spec.preimage (IsOpenImmersion.lift j f hf)
  let b := Spec.preimage (IsOpenImmersion.lift j g hg)
  have fa : Spec.map a ≫ j = f := by
    unfold a
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have gb : Spec.map b ≫ j = g := by
    unfold b
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  rw [← fa, ← gb, ← Category.assoc, ← Category.assoc, cancel_mono,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at h
  have ab : a = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply ι.injective
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) z
  rw [← fa, ← gb, ab]

namespace AbelianVariety
variable {K : Type} [Field K] (A : AbelianVariety K)

/-- Complex points for the embedding of K induced by ι. -/
abbrev ComplexPoints (ι : AlgebraicClosure K →+* ℂ) :=
  A.sections (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom))

def toComplex (ι : AlgebraicClosure K →+* ℂ) : A.Points →+ A.ComplexPoints ι :=
  A.restrict (Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl)

theorem toComplex_injective (ι : AlgebraicClosure K →+* ℂ) :
    Function.Injective (A.toComplex ι) := by
  intro x y h
  change (show geometricSpec K ⟶ A.obj from x) = (show geometricSpec K ⟶ A.obj from y)
  ext1
  apply field_extension_cancel ι
  exact congrArg (fun v : Over.mk (Spec.map (CommRingCat.ofHom ι) ≫
    (geometricSpec K).hom) ⟶ A.obj => v.left) h

end AbelianVariety
end Q473.Variety
