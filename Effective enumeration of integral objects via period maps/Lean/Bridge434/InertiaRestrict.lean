import Mathlib

open NumberField

namespace Bridge434.Inertia

variable {K E : Type*} [Field K] [Field E] [Algebra K E] (L : IntermediateField K E)

def restrictAut : Gal(E/L) →* Gal(E/K) :=
  L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom

theorem restrictAut_apply (g : Gal(E/L)) : restrictAut L g = g.restrictScalars K := rfl

theorem restrictAut_injective : Function.Injective (restrictAut L) := by
  intro g h he
  exact L.fixingSubgroupEquiv.symm.injective (Subtype.ext he)

theorem restrictAut_range : (restrictAut L).range = L.fixingSubgroup := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact (L.fixingSubgroupEquiv.symm g).property
  · intro g hg
    exact ⟨L.fixingSubgroupEquiv ⟨g, hg⟩, rfl⟩

variable [NumberField K] [NumberField E] (w : Ideal (𝓞 E))

theorem mem_inertia_restrict (g : Gal(E/L)) :
    restrictAut L g ∈ w.inertia Gal(E/K) ↔ g ∈ w.inertia Gal(E/L) := by
  rfl

theorem map_inertia :
    (w.inertia Gal(E/L)).map (restrictAut L) = w.inertia Gal(E/K) ⊓ L.fixingSubgroup := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨(mem_inertia_restrict L w g).mpr hg, (L.fixingSubgroupEquiv.symm g).property⟩
  · rintro g ⟨hg, hfix⟩
    rw [← restrictAut_range L] at hfix
    obtain ⟨s, rfl⟩ := hfix
    exact ⟨s, (mem_inertia_restrict L w s).mp hg, rfl⟩

theorem card_inertia_inf :
    Nat.card ↥(w.inertia Gal(E/K) ⊓ L.fixingSubgroup) = Nat.card (w.inertia Gal(E/L)) := by
  rw [← map_inertia L w]
  exact (Nat.card_congr
    ((w.inertia Gal(E/L)).equivMapOfInjective (restrictAut L)
      (restrictAut_injective L)).toEquiv).symm

end Bridge434.Inertia
