import OAI.NumberTheory.Transcendence.Geo.Affine.Union
import OAI.NumberTheory.Transcendence.Geo.Point.Coprod
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory Limits
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem finite_of_finite_family {S : Scheme.{0}} {X Y : SFT S} (f : X ⟶ Y)
    {ι : Type*} [Finite ι] {A : ι → Scheme.{0}} (p : ∀ i, A i ⟶ X.X)
    (cov : ∀ x : X.X, ∃ i, x ∈ Set.range (p i))
    (hf : ∀ i, IsFinite (p i ≫ f.hom)) : IsFinite f.hom := by
  classical
  have aux (s : Set ι) (hs : s.Finite) :
      ∃ (Z : Scheme.{0}) (u : Z ⟶ X.X), IsFinite (u ≫ f.hom) ∧
        ∀ i ∈ s, Set.range (p i) ⊆ Set.range u := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      refine ⟨_, initial.to X.X, ?_, by simp⟩
      rw [initial.hom_ext (initial.to X.X ≫ f.hom) (initial.to Y.X)]
      infer_instance
    | @insert i s _ _ ih =>
      obtain ⟨Z,u,hu,hs⟩ := ih
      have := hf i
      refine ⟨_, coprod.desc (p i) u, ?_, ?_⟩
      · rw [coprod.desc_comp]
        infer_instance
      · intro j hj x hx
        rcases Set.mem_insert_iff.mp hj with hij | hj
        · subst j
          obtain ⟨a,rfl⟩ := hx
          exact ⟨(coprod.inl : _ ⟶ A i ⨿ Z) a, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
        · obtain ⟨z,rfl⟩ := hs j hj hx
          exact ⟨(coprod.inr : _ ⟶ A i ⨿ Z) z, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩
  obtain ⟨Z,u,hu,hcov⟩ := aux Set.univ (Set.finite_univ)
  have : Surjective u := by
    constructor
    intro x
    obtain ⟨i,hi⟩ := cov x
    exact hcov i (Set.mem_univ _) hi
  exact IsFinite.of_comp_surjective u f.hom

theorem finite_etale_sigma {S : Scheme.{0}} {X : SFT S} {ι : Type*} [Finite ι]
    (A : ι → SFT S) (p : ∀ i, A i ⟶ X) (hf : ∀ i, IsFinite (p i).hom)
    (he : ∀ i, Etale (p i).hom) :
    IsFinite (Sigma.desc p).hom ∧ Etale (Sigma.desc p).hom := by
  have eq (i : ι) : (Sigma.ι A i).hom ≫ (Sigma.desc p).hom = (p i).hom :=
    congrArg SFT.Hom.hom (Sigma.ι_comp_desc p i)
  constructor
  · exact finite_of_finite_family (Sigma.desc p) (fun i => (Sigma.ι A i).hom)
      (SFT.exists_sigmaι A) (fun i => by rw [eq]; exact hf i)
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (SFT.sigmaCover A)]
    intro i
    change Etale ((Sigma.ι A i).hom ≫ (Sigma.desc p).hom)
    rw [eq]
    exact he i

#print axioms finite_etale_sigma
end Positive

