import Q472.Spectrum.Branch
import Q472.Spectrum.Independent
import Q472.Arithmetic.Readout

/-!
# Number field rows, scalar extension and cross polynomials

Each row comes from the original primary chains and acts on the ambient
coordinate space. Neither operator needs to preserve the other one's
primary subspaces. The polynomial identities are over the original field.
-/

namespace Q472.Spectrum.Branch.Data

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
  {A B : Module.End K (ι → K)} {z w : ι → K} {M r k N s t : ℕ}
  (D : Data A z M r k)

theorem exists_row (i : ↥D.s) :
    ∃ row : ι → K,
      (∑ l, Polynomial.C (row l) * D.poly i l) = 1 ∧
      ∀ j : ↥D.s, j ≠ i → (∑ l, Polynomial.C (row l) * D.poly j l) = 0 := by
  classical
  have hind := Independent.independent (A ^ M) (fun j : ↥D.s => j.val)
    (fun j => D.x j.val) (fun j => D.d j.val) Subtype.val_injective
    (fun j => (D.terminal j.val j.property).2.1)
    (fun j => (D.terminal j.val j.property).2.2)
  obtain ⟨L, hL⟩ := Linear.Duals.exists_functional hind
    (fun p => if p.2.val = 0 then (if p.1 = i then 1 else 0) else 0)
  let row : ι → K := fun l => L (fun j => if j = l then 1 else 0)
  have hrow (v : ι → K) : (∑ l, row l * v l) = L v := by
    have he : v = ∑ l : ι, v l • (fun j => if j = l then (1 : K) else 0) := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = L (∑ l : ι, v l • (fun j => if j = l then (1 : K) else 0)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [map_smul, smul_eq_mul, mul_comm] <;> rfl
      _ = L v := congrArg L he.symm
  have hp (j : ↥D.s) :
      (∑ l, Polynomial.C (row l) * D.poly j l) =
        Polynomial.C (if j = i then (1 : K) else 0) := by
    unfold poly
    apply PolynomialOrbit.read_poly
    intro u
    rw [hrow]
    exact hL ⟨j, u⟩
  refine ⟨row, by simpa using hp i, ?_⟩
  intro j hji
  simpa [hji] using hp j

noncomputable def row (i : ↥D.s) : ι → K :=
  Classical.choose (D.exists_row i)

noncomputable def vector (σ : K →+* ℂ) (i : ↥D.s) (n : ℕ) (l : ι) : ℂ :=
  σ ((D.poly i l).eval (n : K))

noncomputable def reader (σ : K →+* ℂ) (i : ↥D.s) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ l, σ (D.row i l) * v l
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

noncomputable def cross (E : Data B w N s t) (i : ↥D.s) (j : ↥E.s) : Polynomial K :=
  ∑ l, Polynomial.C (D.row i l) * E.poly j l

theorem cross_eval (E : Data B w N s t) (σ : K →+* ℂ)
    (i : ↥D.s) (j : ↥E.s) (n : ℕ) :
    D.reader σ i (E.vector σ j n) = σ ((D.cross E i j).eval (n : K)) := by
  change (∑ l, σ (D.row i l) * σ ((E.poly j l).eval (n : K))) =
    σ ((Polynomial.evalRingHom (n : K)) (∑ l, Polynomial.C (D.row i l) * E.poly j l))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  change _ = σ ((Polynomial.C (D.row i l) * E.poly j l).eval (n : K))
  rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]

theorem normalized (σ : K →+* ℂ) (i : ↥D.s) (n : ℕ) :
    D.reader σ i (D.vector σ i n) = 1 := by
  have hc : D.cross D i i = 1 := (Classical.choose_spec (D.exists_row i)).1
  rw [D.cross_eval D σ i i n, hc, Polynomial.eval_one, map_one]

theorem off_diagonal (σ : K →+* ℂ) (i j : ↥D.s) (hji : j ≠ i) (n : ℕ) :
    D.reader σ i (D.vector σ j n) = 0 := by
  have hc : D.cross D i j = 0 := (Classical.choose_spec (D.exists_row i)).2 j hji
  rw [D.cross_eval D σ i j n, hc, Polynomial.eval_zero, map_zero]

theorem mapped_expansion (σ : K →+* ℂ) (n : ℕ) :
    (fun l => σ ((A ^ (M * (n + k) + r)) z l)) =
      ∑ i, Spectral.term (Arithmetic.Readout.roots σ D.base) (D.vector σ) n i := by
  funext l
  rw [D.expansion n l, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_mul, map_pow]
  rfl

theorem ratio_infinite (hsep : Separated D.s) (i j : ↥D.s) (hij : i ≠ j) :
    ¬ IsOfFinOrder (D.base i / D.base j) := by
  intro h
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [div_pow, div_eq_one] at he
  apply hij
  apply Subtype.ext
  apply hsep i.val j.val (Or.inl i.property) (Or.inl j.property) n hn
  have hp := congrArg (Units.coeHom K) he
  rw [map_pow, map_pow] at hp
  exact hp

theorem base_infinite (hsep : Separated D.s) (i : ↥D.s) (hi : i.val ≠ 1) :
    ¬ IsOfFinOrder (D.base i) := by
  intro h
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  apply hi
  apply hsep i.val 1 (Or.inl i.property) (Or.inr rfl) n hn
  have hp := congrArg (Units.coeHom K) he
  rw [map_pow, map_one] at hp
  rw [one_pow]
  exact hp

end Q472.Spectrum.Branch.Data
