import Q472.FieldModel.Spectrum

/-!
Rational coordinates of the spectral field. The executable basis vectors
are the coordinate unit vectors. Their images in the quotient field are
the powers of its defining root.
-/

namespace Q472.Arithmetic

structure Frame (K : Type*) [Field K] [NumberField K] where
  n : ℕ
  positive : 0 < n
  degree : Module.finrank ℚ K = n
  basis : Fin n → K
  coord : K → Fin n → ℚ
  expand : ∀ x : K, (∑ j, (coord x j : K) * basis j) = x

namespace Frame

theorem independent {K : Type*} [Field K] [NumberField K] (F : Frame K) :
    LinearIndependent ℚ F.basis := by
  let L : (Fin F.n → ℚ) →ₗ[ℚ] K :=
    { toFun := fun c => ∑ i, c i • F.basis i
      map_add' := by
        intro c e
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        simp [Finset.smul_sum, mul_smul] }
  have hs : Function.Surjective L := by
    intro x
    refine ⟨F.coord x, ?_⟩
    change (∑ i, F.coord x i • F.basis i) = x
    simpa only [Rat.smul_def] using F.expand x
  have hd : Module.finrank ℚ (Fin F.n → ℚ) = Module.finrank ℚ K := by
    rw [F.degree, Module.finrank_pi, Fintype.card_fin]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h : c = 0 := hinj (by rw [map_zero]; exact hc)
  rw [h]
  rfl

open Q472.FieldModel

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

private def vector (i : Fin (Model.dimension A B)) : FieldModel.Spectrum.Scalars A B :=
  ⟨fun j => if j = i then 1 else 0⟩

private theorem vector_image (i : Fin (Model.dimension A B)) :
    FieldModel.Spectrum.equiv A B (vector A B i) =
      AdjoinRoot.root (Lists.poly (Model.polynomial A B)) ^ i.val := by
  change Normal.value (Model.polynomial A B)
    (fun j : Fin (Model.dimension A B) => if j = i then 1 else 0) = _
  rw [Normal.value_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

def standard : Frame (FieldModel.Spectrum.Scalars A B) where
  n := Model.dimension A B
  positive := Model.dimension_pos A B
  degree := FieldModel.Spectrum.degree A B
  basis := vector A B
  coord := fun x => x.data
  expand := by
    intro x
    apply (FieldModel.Spectrum.equiv A B).injective
    rw [map_sum]
    refine Eq.trans ?_ (Normal.value_eq_sum (Model.polynomial A B) x.data).symm
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, map_ratCast, vector_image, Rat.smul_def]

theorem standard_basis (i : Fin (Model.dimension A B)) :
    FieldModel.Spectrum.equiv A B ((standard A B).basis i) =
      AdjoinRoot.root (Lists.poly (Model.polynomial A B)) ^ i.val :=
  vector_image A B i

end Frame
end Q472.Arithmetic
