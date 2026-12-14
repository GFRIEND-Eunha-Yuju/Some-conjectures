import Mathlib

open Filter
noncomputable section
namespace Q475

abbrev Ultra {ι : Type} (U : Ultrafilter ι) := Germ (U : Filter ι) ℂ

variable {ι : Type} (U : Ultrafilter ι)

def germHom : (ι → ℂ) →+* Ultra U where
  toFun f := Germ.ofFun f
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def constHom : ℂ →+* Ultra U where
  toFun c := germHom U (fun _ => c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance ultraAlgebra : Algebra ℂ (Ultra U) := (constHom U).toAlgebra

@[simp] theorem germHom_const (c : ℂ) :
    germHom U (fun _ => c) = algebraMap ℂ (Ultra U) c := rfl

theorem germHom_eq (f g : ι → ℂ) :
    germHom U f = germHom U g ↔ ∀ᶠ i in (U : Filter ι), f i = g i :=
  Germ.coe_eq

theorem germHom_eq_zero (f : ι → ℂ) :
    germHom U f = 0 ↔ ∀ᶠ i in (U : Filter ι), f i = 0 :=
  germHom_eq U f (fun _ => 0)

theorem germHom_ne_zero (f : ι → ℂ) :
    germHom U f ≠ 0 ↔ ∀ᶠ i in (U : Filter ι), f i ≠ 0 := by
  rw [Ne, germHom_eq_zero]
  exact Ultrafilter.eventually_not.symm

end Q475

