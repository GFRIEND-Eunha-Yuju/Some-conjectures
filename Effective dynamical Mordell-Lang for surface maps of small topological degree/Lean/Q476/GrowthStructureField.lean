import Q476.GrowthCarrier
import Q476.GrowthRationalData

namespace Q476.Growth.StructureTable

variable {r : ℕ} {t : StructureTable r}

/-- A realization identifies the executable coordinate field with the
    field that furnished the multiplication table. -/
def realization (h : t.Valid) {K : Type} [Field K] [NumberField K]
    (e : (Fin r → ℚ) ≃ₗ[ℚ] K) (hm : ∀ x y, e (t.mul x y) = e x * e y) :
    Value h ≃+* K where
  toFun x := e x.val
  invFun z := ⟨e.symm z⟩
  left_inv x := Value.ext (e.symm_apply_apply x.val)
  right_inv z := e.apply_symm_apply z
  map_mul' x y := hm x.val y.val
  map_add' x y := map_add e x.val y.val

instance (h : t.Valid) : NumberField (Value h) := by
  have witness := h
  obtain ⟨K, F, N, e, _, hm⟩ := witness
  letI : Field K := F
  letI : NumberField K := N
  exact NumberField.of_ringEquiv K (Value h) (realization h e hm).symm

/-- The stored coordinates of the rational basis vectors are the columns
    of the identity matrix. -/
def rationalTable (h : t.Valid) : RationalTable (Value h) where
  rank := r
  table := fun i => ⟨Pi.single i 1⟩
  valid := by
    have witness := h
    obtain ⟨K, F, N, e, _, hm⟩ := witness
    letI : Field K := F
    letI : NumberField K := N
    let back : K ≃ₗ[ℚ] Value h :=
      SemilinearEquivClass.semilinearEquiv (realization h e hm).symm
    refine ⟨(Pi.basisFun ℚ (Fin r)).map (e.trans back), ?_⟩
    intro i
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    exact Value.ext (e.symm_apply_apply (Pi.single i 1)).symm

def arithmetic (h : t.Valid) : FieldData (Value h) :=
  (rationalTable h).fieldData

end Q476.Growth.StructureTable
