import Q474.Decision.FieldCode
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Basic

/-! One common primitive element suffices for the codes of all field inputs. -/
namespace Q474.Decision.FieldCode

variable {K : Type*} [Field K]

/-- The stack programs using a fixed generator are closed under field operations. -/
def representedSubfield (a : K) : Subfield K where
  carrier := {x | ∃ p : Code, Represents a p x}
  zero_mem' := ⟨[6], zero a⟩
  one_mem' := ⟨[1], one a⟩
  add_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨binary 2 p q, hp.add hq⟩
  neg_mem' := by
    rintro x ⟨p, hp⟩
    exact ⟨binary 3 [6] p, by simpa only [zero_sub] using (zero a).sub hp⟩
  mul_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨binary 4 p q, hp.mul hq⟩
  inv_mem' := by
    rintro x ⟨p, hp⟩
    exact ⟨binary 5 [1] p, by simpa only [one_div] using (one a).div hp⟩

section
variable [CharZero K]

theorem exists_code_of_mem_adjoin (a x : K)
    (hx : x ∈ IntermediateField.adjoin ℚ ({a} : Set K)) :
    ∃ p : Code, Represents a p x := by
  have hrat : ∀ q : ℚ, algebraMap ℚ K q ∈ representedSubfield a := by
    intro q
    exact SubfieldClass.ratCast_mem (representedSubfield a) q
  have hincl : IntermediateField.adjoin ℚ ({a} : Set K) ≤
      (representedSubfield a).toIntermediateField hrat := by
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    exact ⟨[0], gen a⟩
  exact hincl hx

theorem coverage (a : K) (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (x : K) : ∃ p : Code, Represents a p x := by
  apply exists_code_of_mem_adjoin
  rw [ha]
  trivial

end

/-- The same generator works simultaneously for every element of a number field. -/
theorem numberField_coverage (K : Type*) [Field K] [NumberField K] :
    ∃ a : K, IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ ∧
      ∀ x : K, ∃ p : Code, Represents a p x := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  exact ⟨a, ha, coverage a ha⟩

end Q474.Decision.FieldCode
