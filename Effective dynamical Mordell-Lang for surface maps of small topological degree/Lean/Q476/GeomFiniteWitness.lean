import Q476.GeomPointwise
import Q476.GeomGraded

/-!
# Q476. Uniform arithmetic witnesses for finite polynomial families

A single multiplier clears all denominators before a point or a member
of the family is selected. For finitely many exceptional pairs the
coordinates of the second point supply the coefficients of a vector of
monomials of the required bidegree.
-/

namespace Q476

open GeomPointwise

namespace GeomPointwise

variable {K J : Type*} [Field K] [NumberField K] [Fintype J]

theorem Witness.mono {n m e : ℕ} {x : Fin n → J → K} {y : J → K}
    {c : Fin n → ℕ} {A A' : ℝ} (w : Witness x y c m e A) (h : A ≤ A') :
    Witness x y c m e A' := by
  obtain ⟨p, F, hF, heval, hd, hint, hcoeff, hcross⟩ := w
  exact ⟨p, F, hF, heval, hd, hint, fun v j => (hcoeff v j).trans h, hcross⟩

end GeomPointwise

namespace GeomFiniteWitness

open GeomCertificate

variable {K J T : Type*} [Field K] [NumberField K] [Fintype J] [Finite T] {n : ℕ}

private theorem support_scale {σ : Type*} (b : K) (p : MvPolynomial σ K) :
    (MvPolynomial.C b * p).support ⊆ p.support := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  exact right_ne_zero_of_mul hd

/-- The coefficient bound is independent of the chosen evaluation point
and of the index of the nonvanishing vector. -/
theorem uniform_witness
    (p : T → J → MvPolynomial (Sigma (fun _ : Fin n => J) ⊕ J) K)
    (m e : ℕ) (c : Fin n → ℕ)
    (hd : ∀ t j, GeomLocal.HasDegrees (D := fun _ => J) (p t j) m c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (x : Fin n → J → K) (y : J → K),
      (∃ t : T,
        (fun j => MvPolynomial.eval (GeomLocal.coordinates (D := fun _ => J) x y) (p t j)) ≠ 0 ∧
        ∀ i j, MvPolynomial.eval (GeomLocal.coordinates (D := fun _ => J) x y) (p t i) *
          y j ^ (m * (e + 1)) =
          MvPolynomial.eval (GeomLocal.coordinates (D := fun _ => J) x y) (p t j) *
          y i ^ (m * (e + 1))) →
      Witness x y c m e (A : ℝ) := by
  obtain ⟨b, hb, hint⟩ := clear_denominators (D := fun _ : Fin n => J) p
  let q := fun t j => MvPolynomial.C b * p t j
  obtain ⟨A, hA, hcoeff⟩ := exists_coefficient_bound (D := fun _ : Fin n => J) q
  refine ⟨A, by exact_mod_cast hA, ?_⟩
  rintro x y ⟨t, hF, hcross⟩
  refine ⟨q t, fun j => b * MvPolynomial.eval
    (GeomLocal.coordinates (D := fun _ => J) x y) (p t j), ?_, ?_, ?_, ?_, hcoeff t, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hF
    exact Function.ne_iff.mpr ⟨j, mul_ne_zero hb hj⟩
  · intro j
    simp only [q, map_mul, MvPolynomial.eval_C]
  · exact fun j d h => hd t j d (support_scale b (p t j) h)
  · intro j d h
    rw [show q t j = MvPolynomial.C b * p t j from rfl, MvPolynomial.coeff_C_mul]
    exact hint t j d (support_scale b (p t j) h)
  · intro i j
    rw [mul_assoc, mul_assoc, hcross i j]

/-- The coefficient is a power of one output coordinate. The two
indeterminates are chosen so that the monomial does not vanish at the pair. -/
private noncomputable def pairVector (q : J → K) (i j : J) (m B : ℕ) (k : J) :
    MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K :=
  MvPolynomial.C (q k ^ (m * (1 + 1))) *
    (MvPolynomial.X (Sum.inl ⟨0, i⟩) ^ (m * B) * MvPolynomial.X (Sum.inr j) ^ m)

private theorem pair_degrees (q : J → K) (i j : J) (m B : ℕ) (k : J) :
    GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) (pairVector q i j m B k) m ![B] := by
  classical
  have hx : GeomGraded.HasDegrees (K := K) (D := fun _ : Fin 1 => J) (J := J)
      (MvPolynomial.X (Sum.inl ⟨0, i⟩) ^ (m * B)) (fun a => m * ![B] a) 0 := by
    intro d hd
    rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at hd
    subst d
    constructor
    · intro a
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      simp [Finsupp.single_apply]
    · simp
  have hxy := hx.mul (GeomGraded.y_pow_degrees (K := K) (D := fun _ : Fin 1 => J) j m)
  rw [add_zero, zero_add] at hxy
  intro d hd
  exact hxy d (support_scale _ _ hd)

private theorem eval_pair (p q : J → K) (i j : J) (m B : ℕ) (k : J) :
    MvPolynomial.eval (GeomLocal.coordinates (D := fun _ : Fin 1 => J) ![p] q)
        (pairVector q i j m B k) =
      q k ^ (m * (1 + 1)) * (p i ^ (m * B) * q j ^ m) := by
  simp [pairVector, GeomLocal.coordinates]

/-- The degree can be prescribed in advance, so the same degree works
for the curve components and the isolated pairs. -/
theorem finite_pairs (p q : T → J → K) (m B : ℕ)
    (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ t, Witness ![p t] (q t) ![B] m 1 (A : ℝ) := by
  classical
  have hp' : ∀ t, ∃ i, p t i ≠ 0 := fun t => Function.ne_iff.mp (hp t)
  have hq' : ∀ t, ∃ j, q t j ≠ 0 := fun t => Function.ne_iff.mp (hq t)
  choose i hi using hp'
  choose j hj using hq'
  obtain ⟨A, hA, witness⟩ := uniform_witness (n := 1)
    (fun t => pairVector (q t) (i t) (j t) m B) m 1 ![B]
    (fun t => pair_degrees (q t) (i t) (j t) m B)
  refine ⟨A, hA, fun t => witness ![p t] (q t) ⟨t, ?_, ?_⟩⟩
  · apply Function.ne_iff.mpr
    refine ⟨j t, ?_⟩
    simp only [eval_pair, Pi.zero_apply]
    exact mul_ne_zero (pow_ne_zero _ (hj t))
      (mul_ne_zero (pow_ne_zero _ (hi t)) (pow_ne_zero _ (hj t)))
  · intro r s
    rw [eval_pair, eval_pair]
    ac_rfl


/-- The same exponent works on the exceptional pairs and on their
complement. Pairs containing a zero vector impose no condition. -/
theorem finite_exceptional_pairs (s : Set ((J → K) × (J → K))) (hs : s.Finite)
    (m B A : ℕ) :
    ∃ A' : ℕ, 1 ≤ A' ∧ A ≤ A' ∧ ∀ p q : J → K, p ≠ 0 → q ≠ 0 →
      ((p, q) ∉ s → Witness ![p] q ![B] m 1 (A : ℝ)) →
      Witness ![p] q ![B] m 1 (A' : ℝ) := by
  classical
  let good := {z : (J → K) × (J → K) | z ∈ s ∧ z.1 ≠ 0 ∧ z.2 ≠ 0}
  have hgood : good.Finite := hs.subset (fun _ hz => hz.1)
  letI : Fintype ↥good := hgood.fintype
  obtain ⟨C, hC, hw⟩ := finite_pairs (fun z : ↥good => z.val.1)
    (fun z : ↥good => z.val.2) m B (fun z => z.property.2.1) (fun z => z.property.2.2)
  refine ⟨max A C, hC.trans (le_max_right _ _), le_max_left _ _, ?_⟩
  intro p q hp hq h
  by_cases hmem : (p, q) ∈ s
  · exact (hw ⟨(p, q), hmem, hp, hq⟩).mono (Nat.cast_le.mpr (le_max_right A C))
  · exact (h hmem).mono (Nat.cast_le.mpr (le_max_left A C))

/-- An embedding is injective on coordinate vectors and on pairs. The
exceptional set can therefore be given over an arbitrary extension field. -/
theorem finite_exceptional_pairs_map {L : Type*} [Field L] (φ : K →+* L)
    (s : Set ((J → L) × (J → L))) (hs : s.Finite) (m B A : ℕ) :
    ∃ A' : ℕ, 1 ≤ A' ∧ A ≤ A' ∧ ∀ p q : J → K, p ≠ 0 → q ≠ 0 →
      ((φ ∘ p, φ ∘ q) ∉ s → Witness ![p] q ![B] m 1 (A : ℝ)) →
      Witness ![p] q ![B] m 1 (A' : ℝ) := by
  let F : ((J → K) × (J → K)) → (J → L) × (J → L) :=
    fun z => (φ ∘ z.1, φ ∘ z.2)
  have hinj : Function.Injective F := by
    intro z w h
    apply Prod.ext
    · funext j
      exact φ.injective (congrArg (fun u : (J → L) × (J → L) => u.1 j) h)
    · funext j
      exact φ.injective (congrArg (fun u : (J → L) × (J → L) => u.2 j) h)
  exact finite_exceptional_pairs (F ⁻¹' s) (hs.preimage hinj.injOn) m B A

end GeomFiniteWitness

end Q476
