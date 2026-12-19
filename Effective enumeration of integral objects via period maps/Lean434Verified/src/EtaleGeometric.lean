import EtaleSection
import GaloisMatchCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace Q478.External

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem etale_geometric_lift {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω]
    (i : k →+* Ω) {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f]
    (p : Spec (CommRingCat.of k) ⟶ Y) (u : Spec (CommRingCat.of Ω) ⟶ X)
    (h : u ≫ f = Spec.map (CommRingCat.ofHom i) ≫ p) :
    ∃! v : Spec (CommRingCat.of k) ⟶ X,
      v ≫ f = p ∧ Spec.map (CommRingCat.ofHom i) ≫ v = u := by
  let q := Spec.map (CommRingCat.ofHom i)
  let g := pullback.lift q u h.symm
  obtain ⟨s, hs, he⟩ := etale_scheme_section (K := k) (pullback.fst p f)
    (g (closedPoint Ω)) (Subsingleton.elim _ _)
  haveI := etale_section_open (pullback.fst p f) s hs
  have hr : Set.range g ⊆ Set.range s := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (closedPoint Ω)]
    exact ⟨_, he⟩
  have hl := IsOpenImmersion.lift_fac s g hr
  have hq : IsOpenImmersion.lift s g hr = q := by
    have hh := congrArg (fun t => t ≫ pullback.fst p f) hl
    simpa only [Category.assoc, hs, Category.comp_id, g, pullback.lift_fst] using hh
  rw [hq] at hl
  refine ⟨s ≫ pullback.snd p f, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · change q ≫ s ≫ pullback.snd p f = u
    rw [← Category.assoc, hl]
    exact pullback.lift_snd _ _ _
  · intro v hv
    obtain ⟨_, hsurj, hflat⟩ := Bridge434.Cech.field_fpqc i
    haveI : Epi q := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom i))
    apply (cancel_epi q).mp
    rw [← Category.assoc, hl]
    exact hv.2.trans (pullback.lift_snd _ _ _).symm

#print axioms etale_geometric_lift
end Q478.External
