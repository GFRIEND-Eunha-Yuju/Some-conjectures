import Mathlib

/-!
The height estimate in the Northcott argument for saturation of a lattice.
If the coordinates of the numerator belong to [0,n), the height of any
division point is at most the sum of the heights of the generator images.
Finiteness of the corresponding height ball is a separate input.
-/

namespace Q472.Lattice.SmallHeight

variable {G : Type*} [AddCommGroup G] {r : ℕ}

private def basis (i : Fin r) : Fin r → ℤ :=
  fun j => if i = j then 1 else 0

private theorem decompose (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) :
    b = ∑ i, (b i).toNat • basis i := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply]
    simp [basis, nsmul_eq_mul, Int.toNat_of_nonneg (hb j)]
  · intro i _ hij
    rw [Pi.smul_apply]
    simp [basis, hij]
  · simp

private theorem height_sum (h : G → ℝ) (hzero : h 0 = 0)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (f : Fin r → G) (s : Finset (Fin r)) :
    h (∑ i ∈ s, f i) ≤ ∑ i ∈ s, h (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add le_rfl ih)

theorem bound (g : (Fin r → ℤ) →+ G) (h : G → ℝ)
    (hzero : h 0 = 0) (hnonneg : ∀ x, 0 ≤ h x)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hscale : ∀ (n : ℕ) (x : G), h (n • x) = (n : ℝ) * h x) :
    ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (b : Fin r → ℤ),
      (∀ i, 0 ≤ b i ∧ b i < (n : ℤ)) → ∀ z : G, n • z = g b → h z ≤ C := by
  refine ⟨∑ i : Fin r, h (g (basis i)), ?_⟩
  intro n hn b hb z hz
  have expansion : n • z = ∑ i, (b i).toNat • g (basis i) := by
    calc
      n • z = g b := hz
      _ = g (∑ i, (b i).toNat • basis i) :=
        congrArg g (decompose b (fun i => (hb i).1))
      _ = _ := by simp only [map_sum, map_nsmul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  rw [← hscale, expansion, Finset.mul_sum]
  refine (height_sum h hzero hadd (fun i => (b i).toNat • g (basis i))
    Finset.univ).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [hscale]
  apply mul_le_mul_of_nonneg_right _ (hnonneg _)
  have hi : (b i).toNat ≤ n := by
    have := hb i
    omega
  exact_mod_cast hi

end Q472.Lattice.SmallHeight
