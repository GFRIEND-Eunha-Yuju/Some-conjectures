import Mathlib

namespace Q478.Forms
noncomputable section

variable {K E B : Type*} [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) B]

/-- Functions on a twisted set of sheets that descend to K. -/
def sheetAlgebra (K E B : Type*) [Field K] [Field E] [Algebra K E]
    [MulAction (E ≃ₐ[K] E) B] : Subalgebra K (B → E) where
  carrier := {f | ∀ (g : E ≃ₐ[K] E) b, f (g • b) = g (f b)}
  algebraMap_mem' k g _ := (g.commutes k).symm
  one_mem' g _ := (map_one g).symm
  zero_mem' g _ := (map_zero g).symm
  add_mem' := by
    intro f h hf hh g b
    change f (g • b) + h (g • b) = g (f b + h b)
    rw [hf g b, hh g b, map_add]
  mul_mem' := by
    intro f h hf hh g b
    change f (g • b) * h (g • b) = g (f b * h b)
    rw [hf g b, hh g b, map_mul]

variable (K E) (b : B)

def sheetEvaluation : sheetAlgebra K E B →ₐ[K]
    IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[K] E) b) where
  toFun f := ⟨f.val b, by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro g hg
    change g • b = b at hg
    exact (f.property g b).symm.trans (congrArg f.val hg)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable (transitive : ∀ y : B, ∃ g : E ≃ₐ[K] E, g • b = y)

include transitive in
theorem sheetEvaluation_bijective : Function.Bijective (sheetEvaluation K E b) := by
  constructor
  · intro f h he
    have hv : f.val b = h.val b := congrArg Subtype.val he
    apply Subtype.ext
    funext y
    obtain ⟨g, rfl⟩ := transitive y
    rw [f.property g b, h.property g b, hv]
  · intro x
    choose s hs using transitive
    have well (g h : E ≃ₐ[K] E) (he : g • b = h • b) : g x.val = h x.val := by
      have hm : h⁻¹ * g ∈ MulAction.stabilizer (E ≃ₐ[K] E) b := by
        change (h⁻¹ * g) • b = b
        rw [mul_smul, he, inv_smul_smul]
      have hx := (IntermediateField.mem_fixedField_iff _ _).mp x.property _ hm
      change h.symm (g x.val) = x.val at hx
      exact (h.apply_symm_apply _).symm.trans (congrArg h hx)
    refine ⟨⟨fun y => s y x.val, ?_⟩, ?_⟩
    · intro g y
      apply well (s (g • y)) (g * s y)
      rw [hs, mul_smul, hs]
    · apply Subtype.ext
      exact well (s b) 1 ((hs b).trans (one_smul _ b).symm)

/-- On a single orbit evaluation identifies the descended algebra
with the fixed field of the stabilizer of the chosen representative. -/
noncomputable def sheetFieldEquiv (ht : ∀ y : B, ∃ g : E ≃ₐ[K] E, g • b = y) :
    sheetAlgebra K E B ≃ₐ[K]
      IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[K] E) b) :=
  AlgEquiv.ofBijective (sheetEvaluation K E b) (sheetEvaluation_bijective K E b ht)

theorem sheetField_inverse (ht : ∀ y : B, ∃ g : E ≃ₐ[K] E, g • b = y)
    (x : IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[K] E) b))
    (g : E ≃ₐ[K] E) :
    ((sheetFieldEquiv K E b ht).symm x).val (g • b) = g x.val := by
  rw [((sheetFieldEquiv K E b ht).symm x).property g b]
  exact congrArg g (congrArg Subtype.val ((sheetFieldEquiv K E b ht).apply_symm_apply x))

theorem inertia_fixes_sheet_iff [FiniteDimensional K E] (I : Subgroup (E ≃ₐ[K] E)) :
    I ≤ (IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[K] E) b)).fixingSubgroup ↔
      ∀ g ∈ I, g • b = b := by
  rw [IntermediateField.fixingSubgroup_fixedField]
  constructor
  · intro h g hg
    exact h hg
  · intro h g hg
    exact h g hg

end
end Q478.Forms


