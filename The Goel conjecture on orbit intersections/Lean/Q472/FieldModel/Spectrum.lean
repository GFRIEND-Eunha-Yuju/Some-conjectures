import Q472.FieldModel.Carrier
import Q472.FieldModel.Model
import Q472.Spectrum.Integer

/-!
# From two integer matrices to executable spectral tables

For each residue, both tables use the same computed modulus and the same
factorial step. The semantic ring equivalence and the number field proofs
play no part in the searches.
-/

namespace Q472.FieldModel.Spectrum

open Q472.Spectrum

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

abbrev Scalars := Carrier (Model.polynomial A B) (Model.dimension A B) (Model.degree A B)

noncomputable def equiv : Scalars A B ≃+* Model.Field A B :=
  Carrier.equiv _ _ (Model.degree A B)

instance charZero : CharZero (Scalars A B) where
  cast_injective m n h := by
    have he := congrArg (equiv A B) h
    rw [map_natCast, map_natCast] at he
    exact Nat.cast_injective he

noncomputable def linear : Scalars A B ≃ₗ[ℚ] Model.Field A B where
  toFun := equiv A B
  invFun := (equiv A B).symm
  left_inv := (equiv A B).symm_apply_apply
  right_inv := (equiv A B).apply_symm_apply
  map_add' := map_add (equiv A B)
  map_smul' q x := by
    change equiv A B (q • x) = q • equiv A B x
    rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]

instance numberField : NumberField (Scalars A B) := by
  letI := Model.finite A B
  letI : Module.Finite ℚ (Scalars A B) :=
    Module.Finite.of_injective (linear A B).toLinearMap (linear A B).injective
  exact NumberField.of_module_finite ℚ _

theorem degree : Module.finrank ℚ (Scalars A B) = Model.dimension A B :=
  (linear A B).finrank_eq.trans (Model.degree_eq A B)

private theorem transport (C : Matrix (Fin d) (Fin d) ℤ)
    (h : (FieldData.operator (K := Model.Field A B) C).charpoly.Splits) :
    (FieldData.operator (K := Scalars A B) C).charpoly.Splits := by
  rw [FieldData.operator_charpoly] at h ⊢
  have he := h.map (equiv A B).symm.toRingHom
  rw [Polynomial.map_map, show (equiv A B).symm.toRingHom.comp
    (Int.castRingHom (Model.Field A B)) = Int.castRingHom (Scalars A B) from
    Subsingleton.elim _ _] at he
  exact he

theorem splits : (FieldData.operator (K := Scalars A B) A).charpoly.Splits ∧
    (FieldData.operator (K := Scalars A B) B).charpoly.Splits :=
  ⟨transport A B A (Model.splits A B).1, transport A B B (Model.splits A B).2⟩

def table (C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) (r : ℕ)
    (h : C = A ∨ C = B) : Search.Table (Scalars A B) (Fin d) :=
  Integer.table (K := Scalars A B) C x (Model.dimension A B) r (by
    rcases h with he | he
    · rw [he]; exact (splits A B).1
    · rw [he]; exact (splits A B).2)

theorem table_spec (C : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) (r : ℕ)
    (h : C = A ∨ C = B) :
    ∃ D : Branch.Data (FieldData.operator (K := Scalars A B) C)
        (fun i => (x i : Scalars A B)) (Integer.step (Model.dimension A B))
        r (Fintype.card (Fin d)),
      D.s = Search.roots (table A B C x r h) ∧
      D.x = Search.vectors (table A B C x r h) ∧
      D.d = Search.indices (table A B C x r h) ∧ Branch.Separated D.s ∧
      ∀ (n : ℕ) (l : Fin d),
        ((((C ^ (Integer.step (Model.dimension A B) *
          (n + Fintype.card (Fin d)) + r)).mulVec x) l : ℤ) : Scalars A B) =
          ∑ i : ↥D.s, (D.base i : Scalars A B) ^ n *
            (D.poly i l).eval (n : Scalars A B) := by
  have hs : (FieldData.operator (K := Scalars A B) C).charpoly.Splits := by
    rcases h with rfl | rfl
    · exact (splits _ _).1
    · exact (splits _ _).2
  exact Integer.table_spec C x (Model.dimension A B) r hs (degree A B).le

end Q472.FieldModel.Spectrum
