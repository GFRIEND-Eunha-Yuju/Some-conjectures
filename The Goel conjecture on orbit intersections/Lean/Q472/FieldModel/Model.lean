import Q472.FieldModel.Find
import Q472.FieldModel.Operations

/-!
# The number field returned by the joint search

The two matrices determine the modulus and dimension. The list search,
vector arithmetic and inversions depend only on the integer inputs.
-/

namespace Q472.FieldModel.Model

open Q472.Spectrum.FieldData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (A B : Matrix ι ι ℤ)

def dimension : ℕ := (Find.search A B).1.length

def polynomial : List ℚ := Find.modulus (Find.search A B).1

theorem dimension_pos : 0 < dimension A B := (Find.search_spec A B).1

theorem degree : (Lists.poly (polynomial A B)).natDegree = dimension A B := by
  rw [polynomial, Find.modulus_eq, (Monic.monic _).natDegree_map, Monic.degree] <;> rfl

instance irreducible : Fact (Irreducible (Lists.poly (polynomial A B))) :=
  ⟨(Find.search_spec A B).2.choose⟩

abbrev Vector := Fin (dimension A B) → ℚ

noncomputable abbrev Field := AdjoinRoot (Lists.poly (polynomial A B))

instance charZero : CharZero (Field A B) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (Field A B)).injective

theorem splits :
    (operator (K := Field A B) A).charpoly.Splits ∧
      (operator (K := Field A B) B).charpoly.Splits :=
  (Find.search_spec A B).2.choose_spec

theorem degree_eq : Module.finrank ℚ (Field A B) = dimension A B := by
  have hn := (irreducible A B).out.ne_zero
  exact (AdjoinRoot.powerBasis hn).finrank.trans (degree A B)

theorem finite : Module.Finite ℚ (Field A B) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (irreducible A B).out.ne_zero).basis

noncomputable def value : Vector A B → Field A B :=
  Normal.value (polynomial A B)

theorem bijective : Function.Bijective (value A B) :=
  Normal.bijective (polynomial A B) (dimension A B) (degree A B)

def add := Operations.add (polynomial A B) (dimension A B) (degree A B)
def mul := Operations.mul (polynomial A B) (dimension A B) (degree A B)
def neg := Operations.neg (polynomial A B) (dimension A B) (degree A B)
def inv := Operations.inv (polynomial A B) (dimension A B) (degree A B)
def rat := Operations.rat (polynomial A B) (dimension A B) (degree A B)

theorem value_add (v w : Vector A B) :
    value A B (add A B v w) = value A B v + value A B w :=
  Operations.value_add _ _ (degree A B) v w

theorem value_mul (v w : Vector A B) :
    value A B (mul A B v w) = value A B v * value A B w :=
  Operations.value_mul _ _ (degree A B) v w

theorem value_neg (v : Vector A B) :
    value A B (neg A B v) = -value A B v :=
  Operations.value_neg _ _ (degree A B) v

theorem value_inv (v : Vector A B) :
    value A B (inv A B v) = (value A B v)⁻¹ :=
  Operations.value_inv _ _ (degree A B) v

theorem value_rat (q : ℚ) :
    value A B (rat A B q) = algebraMap ℚ (Field A B) q :=
  Operations.value_rat _ _ (degree A B) q

end Q472.FieldModel.Model
