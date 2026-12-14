import Mathlib

/-!
The mixed branch tests the coordinates of P(read(Y n)) - Y n.  Starting
with the finite spectral expansion of Y, we construct scalar expansions
for these tests.  Labels may repeat the same base.  Regrouping on a
progression and bounding the remaining zeros are separate steps.
-/

namespace Q472.Univariate.Closure

variable {K : Type*} [Field K] {x y : ℕ → K}

/-- The finite type of labels need not be the type of distinct bases. -/
def IsExp (x : ℕ → K) : Prop :=
  ∃ (ι : Type) (f : Fintype ι) (a : ι → Kˣ) (p : ι → Polynomial K),
    ∀ n, x n = ∑ i ∈ @Finset.univ ι f, (p i).eval (n : K) * (a i : K) ^ n

theorem term (a : Kˣ) (p : Polynomial K) :
    IsExp (fun n => p.eval (n : K) * (a : K) ^ n) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => p, ?_⟩
  intro n
  simp

theorem constant (c : K) : IsExp (fun _ => c) := by
  simpa using term (1 : Kˣ) (Polynomial.C c)

theorem IsExp.add (hx : IsExp x) (hy : IsExp y) :
    IsExp (fun n => x n + y n) := by
  obtain ⟨ι, f, a, p, he⟩ := hx
  obtain ⟨κ, g, b, q, hf⟩ := hy
  let : Fintype ι := f
  let : Fintype κ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim p q, ?_⟩
  intro n
  simp [he n, hf n, Fintype.sum_sum_type]

theorem IsExp.mul (hx : IsExp x) (hy : IsExp y) :
    IsExp (fun n => x n * y n) := by
  obtain ⟨ι, f, a, p, he⟩ := hx
  obtain ⟨κ, g, b, q, hf⟩ := hy
  let : Fintype ι := f
  let : Fintype κ := g
  refine ⟨ι × κ, inferInstance, fun i => a i.1 * b i.2, fun i => p i.1 * q i.2, ?_⟩
  intro n
  simp only [he n, hf n, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul, Units.val_mul, mul_pow]
  ac_rfl

theorem IsExp.neg (hx : IsExp x) : IsExp (fun n => -x n) := by
  simpa using (constant (-1 : K)).mul hx

theorem IsExp.sub (hx : IsExp x) (hy : IsExp y) :
    IsExp (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem IsExp.pow (hx : IsExp x) (d : ℕ) : IsExp (fun n => x n ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using constant (1 : K)
  | succ d ih => simpa only [pow_succ] using ih.mul hx

theorem IsExp.eval (hx : IsExp x) (p : Polynomial K) :
    IsExp (fun n => p.eval (x n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using (constant c).mul (hx.pow d)

variable {ι : Type*}

theorem isExp_sum (s : Finset ι) (z : ι → ℕ → K) (hz : ∀ i ∈ s, IsExp (z i)) :
    IsExp (fun n => ∑ i ∈ s, z i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (0 : K)
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using (hz i (Finset.mem_insert_self i s)).add hs

theorem isExp_prod (s : Finset ι) (z : ι → ℕ → K) (hz : ∀ i ∈ s, IsExp (z i)) :
    IsExp (fun n => ∏ i ∈ s, z i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (1 : K)
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using (hz i (Finset.mem_insert_self i s)).mul hs

theorem of_expansion (s : Finset ι) (a : ι → Kˣ) (p : ι → Polynomial K)
    (hx : ∀ n, x n = ∑ i ∈ s, (p i).eval (n : K) * (a i : K) ^ n) : IsExp x := by
  have he : x = fun n : ℕ => ∑ i ∈ s, (p i).eval (n : K) * (a i : K) ^ n := funext hx
  rw [he]
  exact isExp_sum s (fun i n => (p i).eval (n : K) * (a i : K) ^ n)
    (fun i _ => term (a i) (p i))

/-- An affine readout of a finite tuple of expanded coordinates. -/
theorem affine_readout (s : Finset ι) (Y : ℕ → ι → K)
    (hY : ∀ i ∈ s, IsExp (fun n => Y n i)) (w : ι → K) (c : K) :
    IsExp (fun n => c + ∑ i ∈ s, w i * Y n i) :=
  (constant c).add (isExp_sum s (fun i n => w i * Y n i)
    (fun i hi => (constant (w i)).mul (hY i hi)))

theorem residual (s : Finset ι) (Y : ℕ → ι → K)
    (hY : ∀ i ∈ s, IsExp (fun n => Y n i)) (w : ι → K) (c : K)
    (P : ι → Polynomial K) (j : ι) (hj : j ∈ s) :
    IsExp (fun n => (P j).eval (c + ∑ i ∈ s, w i * Y n i) - Y n j) :=
  ((affine_readout s Y hY w c).eval (P j)).sub (hY j hj)

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Applying a scalar reader to a vector expansion requires no choice of
coordinates on the ambient space. -/
theorem linear_readout (s : Finset ι) (a : ι → Kˣ) (p : ι → Polynomial K)
    (v : ι → V) (Y : ℕ → V)
    (hY : ∀ n, Y n = ∑ i ∈ s, ((p i).eval (n : K) * (a i : K) ^ n) • v i)
    (read : V →ₗ[K] K) : IsExp (fun n => read (Y n)) := by
  simpa only [hY, map_sum, map_smul, smul_eq_mul] using
    isExp_sum s (fun i n => (p i).eval (n : K) * (a i : K) ^ n * read (v i))
      (fun i _ => (term (a i) (p i)).mul (constant (read (v i))))

/-- One coordinate of the mixed residual, directly from the original
vector expansion.  The scalar polynomial represents that coordinate of P. -/
theorem residual_of_vector_expansion (s : Finset ι) (a : ι → Kˣ) (p : ι → Polynomial K)
    (v : ι → V) (Y : ℕ → V)
    (hY : ∀ n, Y n = ∑ i ∈ s, ((p i).eval (n : K) * (a i : K) ^ n) • v i)
    (read coord : V →ₗ[K] K) (c : K) (P : Polynomial K) :
    IsExp (fun n => P.eval (c + read (Y n)) - coord (Y n)) :=
  (((constant c).add (linear_readout s a p v Y hY read)).eval P).sub
    (linear_readout s a p v Y hY coord)

end Q472.Univariate.Closure
