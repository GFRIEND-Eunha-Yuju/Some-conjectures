import Mathlib

/-!
# Q476. Dimension bounds after forgetting coordinates

The lower bound uses independence over the field of visible functions.
The upper bound clears one common denominator and shifts only the visible
degree. No assumption about the finiteness of the ambient extension is needed.
-/

namespace Q476.GeomRankCompression

variable {K E I J : Type*} [Field K] [Field E] [Algebra K E]

/-- The span of the products of visible coefficients with the given family. -/
def mixedSpan (V : Submodule K E) (a : I → E) : Submodule K E :=
  Submodule.span K {z | ∃ i, ∃ x ∈ V, z = x * a i}

variable [Fintype J]

/-- Evaluate a tuple of visible coefficients on the selected family. -/
def combine (V : Submodule K E) (b : J → E) : (J → V) →ₗ[K] E where
  toFun x := ∑ j, (x j : E) * b j
  map_add' x y := by
    change (∑ j, ((x j : E) + (y j : E)) * b j) =
      (∑ j, (x j : E) * b j) + ∑ j, (y j : E) * b j
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' k x := by
    change (∑ j, (k • (x j : E)) * b j) = k • ∑ j, (x j : E) * b j
    simp only [Finset.smul_sum, smul_mul_assoc]

theorem combine_injective (V : Submodule K E) (F : Subfield E) (b : J → E)
    (visible : ∀ x ∈ V, x ∈ F) (independent : LinearIndependent F b) :
    Function.Injective (combine V b) := by
  intro x y hxy
  have vanishes : combine V b (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  let coeff : J → F := fun j => ⟨((x - y) j).val, visible _ ((x - y) j).property⟩
  have relation : ∑ j, coeff j • b j = 0 := by
    simp only [Algebra.smul_def]
    exact vanishes
  have zero := Fintype.linearIndependent_iff.mp independent coeff relation
  apply sub_eq_zero.mp
  funext j
  exact Subtype.ext (congrArg (fun z : F => z.val) (zero j))

theorem finrank_tuples (J : Type*) [Fintype J] (V : Submodule K E)
    [FiniteDimensional K V] :
    Module.finrank K (J → V) = Fintype.card J * Module.finrank K V := by
  calc
    _ = ∑ _j : J, Module.finrank K V :=
      Module.finrank_pi_fintype K (M := fun _ : J => V)
    _ = _ := by simp [nsmul_eq_mul]

/-- Two possibly multigraded pieces suffice. Multiplication by a nonzero u
embeds the mixed span in the range of the coefficient map at the larger piece. -/
theorem finrank_bounds_at (V W : Submodule K E)
    [FiniteDimensional K V] [FiniteDimensional K W]
    (F : Subfield E) (a : I → E) (b : J → E) (u : E) (v : I → J → E)
    (visible : ∀ x ∈ V, x ∈ F) (independent : LinearIndependent F b)
    (selected : ∀ j, ∃ i, a i = b j)
    (hu : u ≠ 0) (clears : ∀ i, u * a i = ∑ j, v i j * b j)
    (products : ∀ x ∈ V, ∀ i j, x * v i j ∈ W) :
    Fintype.card J * Module.finrank K V ≤ Module.finrank K (mixedSpan V a) ∧
      Module.finrank K (mixedSpan V a) ≤ Fintype.card J * Module.finrank K W := by
  classical
  let scale : E →ₗ[K] E :=
    { toFun := fun x => x * u
      map_add' := fun x y => add_mul x y u
      map_smul' := fun k x => smul_mul_assoc k x u }
  have cleared : mixedSpan V a ≤ (LinearMap.range (combine W b)).comap scale := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, x, hx, rfl⟩
    change (x * a i) * u ∈ LinearMap.range (combine W b)
    refine LinearMap.mem_range.mpr ⟨fun j => ⟨x * v i j, products x hx i j⟩, ?_⟩
    change (∑ j, (x * v i j) * b j) = (x * a i) * u
    calc
      _ = x * ∑ j, v i j * b j := by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = _ := by rw [← clears i]; ring
  let upper : mixedSpan V a →ₗ[K] LinearMap.range (combine W b) :=
    LinearMap.codRestrict _ (scale.comp (mixedSpan V a).subtype) (fun z => cleared z.property)
  have upper_inj : Function.Injective upper := by
    intro x y h
    apply Subtype.ext
    exact mul_right_cancel₀ hu (congrArg (fun z : LinearMap.range (combine W b) => z.val) h)
  letI : FiniteDimensional K (mixedSpan V a) := FiniteDimensional.of_injective upper upper_inj
  have contained : ∀ x : J → V, combine V b x ∈ mixedSpan V a := by
    intro x
    change (∑ j, (x j : E) * b j) ∈ mixedSpan V a
    apply Submodule.sum_mem
    intro j _
    obtain ⟨i, hi⟩ := selected j
    exact Submodule.subset_span ⟨i, (x j).val, (x j).property, by rw [hi]⟩
  let lower : (J → V) →ₗ[K] mixedSpan V a := LinearMap.codRestrict _ (combine V b) contained
  have lower_inj : Function.Injective lower := by
    intro x y h
    exact combine_injective V F b visible independent
      (congrArg (fun z : mixedSpan V a => z.val) h)
  constructor
  · rw [← finrank_tuples J V]
    exact LinearMap.finrank_le_finrank_of_injective (f := lower) lower_inj
  · calc
      _ ≤ Module.finrank K (LinearMap.range (combine W b)) :=
        LinearMap.finrank_le_finrank_of_injective (f := upper) upper_inj
      _ ≤ Module.finrank K (J → W) := (combine W b).finrank_range_le
      _ = _ := finrank_tuples J W

/-- A fixed clearing degree c gives bounds with the same multiplicity at
indices n and n+c. The multiplication law alone suffices for this step. -/
theorem finrank_bounds (U : ℕ → Submodule K E) [∀ n, FiniteDimensional K (U n)]
    (F : Subfield E) (a : I → E) (b : J → E) (u : E) (v : I → J → E) (c : ℕ)
    (visible : ∀ n, ∀ x ∈ U n, x ∈ F) (independent : LinearIndependent F b)
    (selected : ∀ j, ∃ i, a i = b j)
    (hu : u ≠ 0) (clears : ∀ i, u * a i = ∑ j, v i j * b j)
    (hv : ∀ i j, v i j ∈ U c)
    (products : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m)) (n : ℕ) :
    Fintype.card J * Module.finrank K (U n) ≤ Module.finrank K (mixedSpan (U n) a) ∧
      Module.finrank K (mixedSpan (U n) a) ≤ Fintype.card J * Module.finrank K (U (n + c)) :=
  finrank_bounds_at (U n) (U (n + c)) F a b u v (visible n) independent selected hu clears
    (fun x hx i j => products n c x hx (v i j) (hv i j))

end Q476.GeomRankCompression
