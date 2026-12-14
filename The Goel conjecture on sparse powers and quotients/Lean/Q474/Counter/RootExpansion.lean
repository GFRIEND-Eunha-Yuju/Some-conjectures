import Q474.Counter.RootDegree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.EquivFin

/-! From a recurrence annihilated by an irreducible polynomial to a power sum.
Vandermonde interpolation treats the initial window. The nonzero leading
coefficient then determines every later value by induction. -/

namespace Q474.Counter

open Polynomial

variable {K ι : Type*} [Field K]

private theorem interpolate_window {d : ℕ} (b : Fin d → K)
    (hinj : Function.Injective b) (u : Fin d → K) :
    ∃ c : Fin d → K, ∀ n : Fin d, u n = ∑ i, c i * b i ^ n.val := by
  let V : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun c n => ∑ i, c i * b i ^ n.val
      map_add' := by
        intro c c'
        funext n
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro k c
        funext n
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hi : Function.Injective V := by
    intro x y h
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
    intro n
    have hz : V (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact congrFun hz n
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hi u
  exact ⟨c, fun n => (congrFun hc n).symm⟩

variable [Algebra ℚ K] {f : ℚ[X]}

/-- Transport the original rational recurrence to the chosen splitting field. -/
theorem recurrence_map_rat (u : ℕ → ℤ)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (f.natDegree + 1),
      algebraMap ℚ K (f.coeff i) * (u (n + i) : K) = 0 := by
  simpa only [map_sum, map_mul, map_intCast, map_zero] using
    congrArg (algebraMap ℚ K) (hrec n)

/-- Leading coefficient cancellation works for nonmonic annihilators as well. -/
theorem recurrence_initial_unique (hf : f ≠ 0) (u v : ℕ → K)
    (hu : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      algebraMap ℚ K (f.coeff i) * u (n + i) = 0)
    (hv : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      algebraMap ℚ K (f.coeff i) * v (n + i) = 0)
    (hinit : ∀ n < f.natDegree, u n = v n) : ∀ n, u n = v n := by
  have hl : algebraMap ℚ K (f.coeff f.natDegree) ≠ 0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hf
    exact (algebraMap ℚ K).injective (h.trans (map_zero (algebraMap ℚ K)).symm)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < f.natDegree
    · exact hinit m hm
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
    rw [Nat.add_comm] at hn
    have h₁ := hu n
    have h₂ := hv n
    rw [Finset.sum_range_succ] at h₁ h₂
    have he : (∑ i ∈ Finset.range f.natDegree, algebraMap ℚ K (f.coeff i) * u (n + i)) =
        ∑ i ∈ Finset.range f.natDegree, algebraMap ℚ K (f.coeff i) * v (n + i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih (n + i) (by omega)]
    rw [he] at h₁
    rw [hn]
    exact mul_left_cancel₀ hl (add_left_cancel (h₁.trans h₂.symm))

variable [Fintype ι]

/-- Every power sum over the indicated roots satisfies the same recurrence. -/
theorem rootFamily_recurrence (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (c : ι → K) (n : ℕ) :
    ∑ i ∈ Finset.range (f.natDegree + 1),
      algebraMap ℚ K (f.coeff i) * (∑ j, c j * (b j : K) ^ (n + i)) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := hb j
  rw [IsRoot.def, eval_map_algebraMap, aeval_eq_sum_range] at h
  simp only [Algebra.smul_def] at h
  calc
    _ = (c j * (b j : K) ^ n) * (∑ i ∈ Finset.range (f.natDegree + 1),
        algebraMap ℚ K (f.coeff i) * (b j : K) ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ac_rfl
    _ = 0 := by rw [h, mul_zero]

/-- A complete nondegenerate indexing permits arbitrary ordering of the roots. -/
theorem rootFamily_expansion [IsSplittingField ℚ K f] (hf : Irreducible f)
    (b : ι → Kˣ) (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) (u : ℕ → ℤ)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      algebraMap ℚ K (f.coeff i) * (u (n + i) : K) = 0) :
    ∃ c : ι → K, ∀ n : ℕ, (u n : K) = ∑ i, c i * (b i : K) ^ n := by
  let e : Fin f.natDegree ≃ ι :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (rootFamily_card hf b hb hall hnt).symm)
  have hinj : Function.Injective (fun i => (b i : K)) := by
    intro i j hij
    have he : b i = b j := Units.ext hij
    exact rootFamily_pow_injective b hnt (w := 1) Nat.one_pos
      (congrArg (fun z : Kˣ => z ^ (1 : ℕ)) he)
  obtain ⟨a, ha⟩ := interpolate_window (fun i => (b (e i) : K))
    (hinj.comp e.injective) (fun n => (u n.val : K))
  let c : ι → K := fun i => a (e.symm i)
  refine ⟨c, recurrence_initial_unique hf.ne_zero (fun n => (u n : K))
    (fun n => ∑ i, c i * (b i : K) ^ n) hrec (rootFamily_recurrence b hb c) ?_⟩
  intro n hn
  rw [← Equiv.sum_comp e (fun i => c i * (b i : K) ^ n)]
  simpa only [c, Equiv.symm_apply_apply] using ha ⟨n, hn⟩

end Q474.Counter
