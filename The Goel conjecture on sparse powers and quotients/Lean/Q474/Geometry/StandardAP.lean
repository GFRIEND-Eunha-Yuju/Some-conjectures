import Q474.Geometry.EffectiveGeometry
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ProjectiveTest
import OAI.NumberTheory.EffectiveVojta.HomogeneousEquations

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest PSpace
noncomputable section

variable (K : Type) [Field K] (s : Shape) (j : Fin s.n)

abbrev standardAP : AP K := ⟨s.n, ⟨[MvPolynomial.X j - 1]⟩⟩

theorem standard_solves {A : Type} [CommRing A] (ρ : K →+* A) (a : Fin s.n → A) :
    (standardAP K s j).eqns.Solves ρ a ↔ a j = 1 := by
  change (∀ p ∈ [MvPolynomial.X j - 1], MvPolynomial.eval₂ ρ a p = 0) ↔ _
  simp [MvPolynomial.eval₂_sub, sub_eq_zero]

theorem standard_unimod :
    Unimod ((standardAP K s j).eqns.gen ∘ s.enum) := by
  apply unimod_of_isUnit (i := s.enum.symm j)
  have h := (standard_solves K s j ..).mp (standardAP K s j).eqns.solves
  change IsUnit ((standardAP K s j).eqns.gen (s.enum (s.enum.symm j)))
  erw [Equiv.apply_symm_apply, h]
  exact isUnit_one

def standardMap : (standardAP K s j).obj ⟶ target s (base (Sp K)) where
  hom := prod.lift (standardAP K s j).obj.π (ofVec _ (standard_unimod K s j)).hom
  over := by
    change _ ≫ prod.fst ≫ 𝟙 _ = _
    rw [prod.lift_fst_assoc, Category.comp_id]

theorem standard_rep {A : Type} [CommRing A] (x : (standardAP K s j).obj.X.pt A) :
    Rep ((vectorMap s (base (Sp K))).pt ((standardMap K s j).hom.pt x))
      ((standardAP K s j).atPt x ∘ s.enum) := by
  rw [← Scheme.pt.pt_comp]
  unfold standardMap vectorMap
  simp only [prod.lift_snd]
  have h := (rep_ofVec _ (standard_unimod K s j)).map x.toRingHom
  rw [← Scheme.pt.pt_hom, Sp.pt_toRingHom] at h
  exact h

theorem standard_iff {A : Type} [CommRing A] (y : (target s (base (Sp K))).X.pt A)
    (u : Fin s.n → A) :
    (∃ x, (standardMap K s j).hom.pt x = y ∧ (standardAP K s j).atPt x = u) ↔
      u j = 1 ∧ Rep ((vectorMap s (base (Sp K))).pt y) (u ∘ s.enum) := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨(standard_solves K s j ..).mp ((standardAP K s j).atPt_solves x),
      standard_rep K s j x⟩
  · rintro ⟨h,hy⟩
    let ρ := ((target s (base (Sp K))).π.pt y).toRingHom
    obtain ⟨x,hx,hv⟩ := ((standardAP K s j).exists_pt_iff ρ u).mpr
      ((standard_solves K s j ρ u).mpr h)
    refine ⟨x,Scheme.pt.ext (prod.hom_ext ?_ ?_),hv⟩
    · have hb := ((standardMap K s j).pt_over x).trans hx
      rw [show Sp.pt ρ = (target s (base (Sp K))).π.pt y from Sp.pt_toRingHom _] at hb
      have hπ : (target s (base (Sp K))).π = prod.fst := Category.comp_id _
      rw [hπ] at hb
      exact congrArg Scheme.pt.hom hb
    · have ht := standard_rep K s j x
      rw [hv] at ht
      exact congrArg Scheme.pt.hom (ht.unique hy)

variable {K s} {X : SchFT K}
abbrev shapeEmbedding (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom) :
    ProjectiveEmbedding X.π where
  ι := s.I
  n := s.n
  index := s.enum.symm
  j := f.hom ≫ prod.snd
  closed := by
    have h : f.hom ≫ prod.fst = X.π := by
      simpa [target, base] using f.over
    erw [← h, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    exact hf

end
end Q474.Geometry
