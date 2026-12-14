import Q472.Expansion.Direct
import Q472.Expansion.Iterate
import Q472.Expansion.Primary
import Q472.Expansion.Weights
import Q472.Spectral

/-!
# Expansion of two matrix orbits from their primary components

The input records primary vectors and terminal nilpotent exponents after
the zero root has been removed. The two operators may differ, and the
primary subspaces on opposite sides need not be compatible.
-/

namespace Q472.Expansion.Orbit

open Q472.Pairing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

structure Data (A : Module.End ℂ V) (z : V) (I : Type*) [Fintype I] where
  a : I → ℂ
  x : I → V
  d : I → ℕ
  distinct : Function.Injective a
  nonzero : ∀ i, a i ≠ 0
  sum_eq : z = ∑ i, x i
  last : ∀ i, ((A - a i • 1) ^ d i) (x i) ≠ 0
  next : ∀ i, ((A - a i • 1) ^ (d i + 1)) (x i) = 0

namespace Data

variable {I J : Type*} [Fintype I] [Fintype J]
  {A B : Module.End ℂ V} {z w : V} (D : Data A z I)

noncomputable def coeff (i : I) (k : Fin (D.d i + 1)) : V :=
  ((A - D.a i • 1) ^ k.val) (D.x i)

noncomputable def poly (i : I) : ℕ → V :=
  Linear.Pair.vectorPolynomial (D.coeff i) (fun k => Weights.weight (D.a i) k.val)

theorem component (i : I) (n : ℕ) :
    (A ^ n) (D.x i) = Spectral.term D.a D.poly n i := by
  rw [Iterate.pow_apply_eq_sum A (A - D.a i • 1) (D.a i) (D.x i) (D.d i) n
    (by abel) (D.next i)]
  unfold Spectral.term poly Linear.Pair.vectorPolynomial
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold coeff
  rw [← mul_smul, Weights.scaled_eval _ (D.nonzero i)]

theorem expansion (n : ℕ) :
    (A ^ n) z = ∑ i, Spectral.term D.a D.poly n i := by
  calc
    (A ^ n) z = (A ^ n) (∑ i, D.x i) := congrArg (fun v => (A ^ n) v) D.sum_eq
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => D.component i n)

theorem independent :
    LinearIndependent ℂ
      (fun p : Sigma (fun i => Fin (D.d i + 1)) => D.coeff p.1 p.2) := by
  obtain ⟨S, hS, hmem⟩ :=
    Primary.exists_independent A D.a D.d D.x D.distinct D.next
  exact Direct.linearIndependent_sigma (v := D.coeff) hS
    (fun i => Linear.Chain.linearIndependent_pow_apply (A - D.a i • 1)
      (D.x i) (D.d i) (D.last i) (D.next i)) hmem

theorem exists_reader (i : I) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ n, L (D.poly i n) = 1) ∧
      ∀ j, j ≠ i → ∀ n, L (D.poly j n) = 0 := by
  classical
  obtain ⟨L, hL⟩ := Linear.Duals.exists_functional D.independent
    (fun p => if p.1 = i ∧ p.2.val = 0 then 1 else 0)
  have hcoeff (j : I) (k : Fin (D.d j + 1)) :
      L (D.coeff j k) = if j = i ∧ k.val = 0 then 1 else 0 := hL ⟨j, k⟩
  refine ⟨L, ?_, ?_⟩
  · intro n
    unfold poly Linear.Pair.vectorPolynomial
    rw [map_sum, Finset.sum_eq_single_of_mem (0 : Fin (D.d i + 1)) (Finset.mem_univ _)]
    · simp [map_smul, hcoeff, Weights.weight_zero]
    · intro k _ hk
      have hk' : k.val ≠ 0 := fun he => hk (Fin.ext he)
      simp [map_smul, hcoeff, hk']
  · intro j hji n
    simp [poly, Linear.Pair.vectorPolynomial, map_smul, hcoeff, hji]

noncomputable def reader (i : I) : V →ₗ[ℂ] ℂ :=
  Classical.choose (D.exists_reader i)

theorem normalized (i : I) (n : ℕ) : D.reader i (D.poly i n) = 1 :=
  (Classical.choose_spec (D.exists_reader i)).1 n

theorem off_diagonal (i j : I) (hji : j ≠ i) (n : ℕ) :
    D.reader i (D.poly j n) = 0 :=
  (Classical.choose_spec (D.exists_reader i)).2 j hji n

theorem read_pow (i : I) (n : ℕ) : D.reader i ((A ^ n) z) = D.a i ^ n := by
  rw [D.expansion n, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [Spectral.term, map_smul, D.normalized]
  · intro j _ hji
    simp [Spectral.term, map_smul, D.off_diagonal i j hji]

theorem injective_term (n : ℕ) : Function.Injective (Spectral.term D.a D.poly n) := by
  intro i j h
  by_contra hij
  have he := congrArg (D.reader i) h
  simp only [Spectral.term, map_smul, smul_eq_mul, D.normalized,
    D.off_diagonal i j (Ne.symm hij), mul_one, mul_zero] at he
  exact pow_ne_zero n (D.nonzero i) he

noncomputable def cross (L : V →ₗ[ℂ] ℂ) (i : I) : Polynomial ℂ :=
  Classical.choose (Linear.Pair.linear_evaluation (D.coeff i)
    (fun k => Weights.weight (D.a i) k.val) L)

theorem cross_eval (L : V →ₗ[ℂ] ℂ) (i : I) (n : ℕ) :
    L (D.poly i n) = (D.cross L i).eval (n : ℂ) :=
  Classical.choose_spec (Linear.Pair.linear_evaluation (D.coeff i)
    (fun k => Weights.weight (D.a i) k.val) L) n

/-- The spectral matching criterion at the original matrix iterates. The
remaining external inputs concern scalar encoding and arithmetic bounds. -/
theorem matching_ratios (E : Data B w J) {W : Type*} [AddCommGroup W]
    {n m C R : ℕ} (encoded : I ⊕ J → W)
    (henc : ∀ s : Finset (I ⊕ J),
      (∑ t ∈ s, Matching.signed (Spectral.term D.a D.poly n)
        (Spectral.term E.a E.poly m) t) = 0 ↔ (∑ t ∈ s, encoded t) = 0)
    (hC : 0 < C) (hm : m ≤ C * (n + 1)) (hn : n ≤ C * (m + 1))
    (hrep : Separation.RepeatedBounds encoded n m R)
    (hgt : Height.Threshold.bound C R < max n m)
    (hcutN : ∀ i j,
      Linear.Growth.cutoff (D.cross (E.reader j) i) (E.cross (D.reader i) j) < (n : ℝ))
    (hcutM : ∀ i j,
      Linear.Growth.cutoff (E.cross (D.reader i) j) (D.cross (E.reader j) i) < (m : ℝ)) :
    (A ^ n) z = (B ^ m) w ↔
      ∃ e : I ≃ J, ∀ i, D.a i ^ n = E.a (e i) ^ m * D.reader i (E.poly (e i) 0) ∧
        D.reader i (E.poly (e i) 0) • D.poly i n = E.poly (e i) m := by
  rw [D.expansion n, E.expansion m]
  exact Spectral.matching_ratios D.nonzero E.nonzero D.reader E.reader
    D.normalized E.normalized (fun i j => E.cross (D.reader i) j)
    (fun i j => D.cross (E.reader j) i)
    (fun i j => E.cross_eval (D.reader i) j)
    (fun i j => D.cross_eval (E.reader j) i)
    encoded henc (D.injective_term n) (E.injective_term m)
    hC hm hn hrep hgt hcutN hcutM

end Data

end Q472.Expansion.Orbit
