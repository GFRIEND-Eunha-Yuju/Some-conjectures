import Q472.Arithmetic.Frame

/-! A number field presented by its rational defining polynomial.
The degree is supplied as an integer and is checked by the input condition.
The quotient field appears only in proofs. -/

namespace Q472.FieldModel.Input

structure Definition where
  polynomial : List ℚ
  degree : ℕ
  exact_degree : (Lists.poly polynomial).natDegree = degree
  irreducible : Irreducible (Lists.poly polynomial)

variable (P : Definition)

abbrev Scalars := Carrier P.polynomial P.degree P.exact_degree

instance irreducible : Fact (Irreducible (Lists.poly P.polynomial)) := ⟨P.irreducible⟩

noncomputable abbrev Quotient := AdjoinRoot (Lists.poly P.polynomial)

instance charZeroQuotient : CharZero (Quotient P) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (Quotient P)).injective

noncomputable def equiv : Scalars P ≃+* Quotient P :=
  Carrier.equiv _ _ P.exact_degree

instance charZero : CharZero (Scalars P) where
  cast_injective m n h := by
    have he := congrArg (equiv P) h
    rw [map_natCast, map_natCast] at he
    exact Nat.cast_injective he

noncomputable def linear : Scalars P ≃ₗ[ℚ] Quotient P where
  toFun := equiv P
  invFun := (equiv P).symm
  left_inv := (equiv P).symm_apply_apply
  right_inv := (equiv P).apply_symm_apply
  map_add' := map_add (equiv P)
  map_smul' q x := by
    change equiv P (q • x) = q • equiv P x
    rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]

instance numberField : NumberField (Scalars P) := by
  letI : Module.Finite ℚ (Quotient P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis P.irreducible.ne_zero).basis
  letI : Module.Finite ℚ (Scalars P) :=
    Module.Finite.of_injective (linear P).toLinearMap (linear P).injective
  exact NumberField.of_module_finite ℚ _

theorem degree : Module.finrank ℚ (Scalars P) = P.degree :=
  (linear P).finrank_eq.trans
    ((AdjoinRoot.powerBasis P.irreducible.ne_zero).finrank.trans P.exact_degree)

def vector (i : Fin P.degree) : Scalars P := ⟨fun j => if j = i then 1 else 0⟩

theorem vector_image (i : Fin P.degree) :
    equiv P (vector P i) = AdjoinRoot.root (Lists.poly P.polynomial) ^ i.val := by
  change Normal.value P.polynomial (fun j : Fin P.degree => if j = i then 1 else 0) = _
  rw [Normal.value_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

def frame : Arithmetic.Frame (Scalars P) where
  n := P.degree
  positive := (degree P) ▸ Module.finrank_pos
  degree := degree P
  basis := vector P
  coord := fun x => x.data
  expand := by
    intro x
    apply (equiv P).injective
    rw [map_sum]
    refine Eq.trans ?_ (Normal.value_eq_sum P.polynomial x.data).symm
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, map_ratCast, vector_image, Rat.smul_def]

end Q472.FieldModel.Input

#print axioms Q472.FieldModel.Input.degree
