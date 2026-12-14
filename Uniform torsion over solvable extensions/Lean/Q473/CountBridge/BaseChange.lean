import Mathlib

/-!
# Descent of non-density along field extension

The inverse image of the range of a section is the range of its base
change. Over the spectrum of a field this proves uniqueness of the
topological point above each rational point.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.CountBridge

universe u

variable {X S T : Scheme.{u}}

/-- The set of scheme points arising from sections of the structure map. -/
def sectionPoints (f : X ⟶ S) : Set X :=
  {x | ∃ s : S ⟶ X, s ≫ f = 𝟙 S ∧ x ∈ Set.range s}

theorem preimage_section_range (f : X ⟶ S) (g : T ⟶ S)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    pullback.fst f g ⁻¹' Set.range s ⊆
      Set.range (pullback.lift (g ≫ s) (𝟙 T)
        (show (g ≫ s) ≫ f = 𝟙 T ≫ g by rw [Category.assoc, hs, Category.comp_id,
          Category.id_comp])) := by
  let p := pullback.fst f g
  let q := pullback.snd f g
  let a := pullback.fst p s
  let b := pullback.snd p s
  let t : T ⟶ pullback f g := pullback.lift (g ≫ s) (𝟙 T)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have e : a ≫ p = b ≫ s := pullback.condition
  have e' : p ≫ f = q ≫ g := pullback.condition
  have c : (a ≫ q) ≫ g = b := by
    rw [Category.assoc, ← e', ← Category.assoc, e, Category.assoc, hs, Category.comp_id]
  have h : (a ≫ q) ≫ t = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, show t ≫ pullback.fst f g = g ≫ s from pullback.lift_fst _ _ _,
        ← Category.assoc, c]
      exact e.symm
    · rw [Category.assoc, show t ≫ pullback.snd f g = 𝟙 T from pullback.lift_snd _ _ _,
        Category.comp_id]
  change p ⁻¹' Set.range s ⊆ Set.range t
  rw [← Scheme.Pullback.range_fst p s]
  rintro _ ⟨z, rfl⟩
  exact ⟨(a ≫ q) z, by rw [← Scheme.Hom.comp_apply, h]⟩

theorem not_dense_of_base_change [IsIntegral S] [Subsingleton S]
    (f : X ⟶ S) (g : T ⟶ S)
    (h : ¬ Dense (sectionPoints (pullback.snd f g))) :
    ¬ Dense (sectionPoints f) := by
  intro hd
  apply h
  refine dense_iff_inter_open.mpr fun V hV hne => ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, s, hs, hzs⟩ :=
    dense_iff_inter_open.mp hd (pullback.fst f g '' V)
      ((pullback.fst f g).isOpenMap V hV) (hne.image (pullback.fst f g))
  exact ⟨z, hz, _, pullback.lift_snd _ _ _, preimage_section_range f g s hs hzs⟩

end Q473.CountBridge
