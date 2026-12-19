import Mathlib

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech
universe u v
set_option synthInstance.maxSize 1000
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Small.{u} ι] {X : ι → Scheme.{u}} {S U : Scheme.{u}}
    (p : ∀ i, X i ⟶ S)

theorem coproduct_cover (he : ∀ i, Etale (p i))
    (hs : ∀ s : S, ∃ i, ∃ x : X i, p i x = s) :
    Etale (Sigma.desc p) ∧ Surjective (Sigma.desc p) := by
  letI : HasRingHomProperty @Etale.{u} RingHom.Etale := inferInstance
  letI : IsZariskiLocalAtSource @Etale.{u} := inferInstance
  refine ⟨IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) (f := p) he,
    ⟨fun s => ?_⟩⟩
  obtain ⟨i, x, hx⟩ := hs s
  refine ⟨Sigma.ι X i x, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hx]

theorem coproduct_lift (q : U ⟶ S) (f : ∀ i, X i ⟶ U)
    (hf : ∀ i, f i ≫ q = p i) :
    ∃! g : (∐ X) ⟶ U, g ≫ q = Sigma.desc p ∧ ∀ i, Sigma.ι X i ≫ g = f i := by
  refine ⟨Sigma.desc f, ⟨?_, fun i => by rw [Sigma.ι_comp_desc]⟩, ?_⟩
  · apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, hf]
  · intro g hg
    apply Sigma.hom_ext
    intro i
    rw [hg.2 i, Sigma.ι_comp_desc]

theorem single_etale_cover (he : ∀ i, Etale (p i))
    (hs : ∀ s : S, ∃ i, ∃ x : X i, p i x = s)
    (q : U ⟶ S) (f : ∀ i, X i ⟶ U) (hf : ∀ i, f i ≫ q = p i) :
    ∃ (A : Scheme.{u}) (a : A ⟶ S) (z : A ⟶ U),
      Etale a ∧ Surjective a ∧ z ≫ q = a := by
  obtain ⟨ha, hs'⟩ := coproduct_cover p he hs
  obtain ⟨g, hg, _⟩ := coproduct_lift p q f hf
  exact ⟨∐ X, Sigma.desc p, g, ha, hs', hg.1⟩

#print axioms single_etale_cover
end Bridge434.Cech
