import Q475.Ultra

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}

/-- The map on character lattices induced by an integer matrix. -/
def rowMap (M : Fin n → Fin r → ℤ) : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun v := ∑ i, v i • M i
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_assoc]

theorem rowMap_apply (M : Fin n → Fin r → ℤ) (v : Fin n → ℤ) (j : Fin r) :
    rowMap M v j = ∑ i, v i * M i j := by
  change (∑ i, v i • M i) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem character_exp_sum {s : ℕ} (α : Fin s → ℂ) (hα : ∀ j, α j ≠ 0)
    (v : Fin s → ℤ) :
    (∏ j, α j ^ v j) = Complex.exp (∑ j, (v j : ℂ) * Complex.log (α j)) := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_int_mul, Complex.exp_log (hα j)]

private theorem generator_character_value (M : Fin n → Fin r → ℤ)
    (α : Fin r → ℂ) (ζ : Fin n → ℂ) (ha : ∀ t, α t ≠ 0)
    (hz : ∀ i, ζ i ≠ 0) (v : Fin n → ℤ) :
    (∏ i, (ζ i * ∏ t, α t ^ M i t) ^ v i) =
      (∏ i, ζ i ^ v i) * ∏ t, α t ^ rowMap M v t := by
  have hexp (i : Fin n) : ζ i * (∏ t, α t ^ M i t) =
      Complex.exp (Complex.log (ζ i) + ∑ t, (M i t : ℂ) * Complex.log (α t)) := by
    rw [Complex.exp_add, Complex.exp_log (hz i), character_exp_sum α ha (M i)]
  simp only [hexp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  rw [character_exp_sum ζ hz v, character_exp_sum α ha (rowMap M v), ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, rowMap_apply, Int.cast_sum,
    Int.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem generator_character (U : Ultrafilter ι) (x : ι → Fin n → ℂ)
    (M : ι → Fin n → Fin r → ℤ) (α : Fin r → ℂ) (ζ : Fin n → ℂ)
    (ha : ∀ t, α t ≠ 0) (hz : ∀ i, ζ i ≠ 0)
    (hx : ∀ᶠ a in (U : Filter ι), ∀ i, Complex.exp (x a i) =
      ζ i * ∏ t, α t ^ M a i t) (v : Fin n → ℤ) :
    (∏ i, (germHom U (fun a => Complex.exp (x a i))) ^ v i) =
      germHom U (fun a => (∏ i, ζ i ^ v i) * ∏ t, α t ^ (rowMap (M a) v t)) := by
  have hp (i : Fin n) : (germHom U (fun a => Complex.exp (x a i))) ^ v i =
      germHom U (fun a => Complex.exp (x a i) ^ v i) := rfl
  simp only [hp, ← map_prod]
  apply (germHom_eq U _ _).mpr
  filter_upwards [hx] with a ha'
  simp only [Finset.prod_apply, ha']
  exact generator_character_value (M a) α ζ ha hz v

theorem generator_row_algebraic (U : Ultrafilter ι) (M : ι → Fin n → Fin r → ℤ)
    (K : IntermediateField ℂ (Ultra U))
    (hM : ∀ i j, IsAlgebraic K (germHom U (fun a => (M a i j : ℂ))))
    (v : Fin n → ℤ) (j : Fin r) :
    IsAlgebraic K (germHom U (fun a => (rowMap (M a) v j : ℂ))) := by
  have hsum : germHom U (fun a => (rowMap (M a) v j : ℂ)) =
      ∑ i, algebraMap ℂ (Ultra U) (v i : ℂ) *
        germHom U (fun a => (M a i j : ℂ)) := by
    simp only [← germHom_const, ← map_mul, ← map_sum]
    apply congrArg (germHom U)
    funext a
    simp only [Finset.sum_apply, Pi.mul_apply, rowMap_apply, Int.cast_sum, Int.cast_mul]
  rw [hsum]
  apply mem_algebraicClosure_iff.mp
  apply IntermediateField.sum_mem
  intro i _
  apply mem_algebraicClosure_iff.mpr
  have hv : IsAlgebraic K (algebraMap ℂ (Ultra U) (v i : ℂ)) :=
    isAlgebraic_algebraMap (A := Ultra U)
      (⟨algebraMap ℂ (Ultra U) (v i : ℂ), K.algebraMap_mem _⟩ : K)
  exact hv.mul (hM i j)

end Q475
