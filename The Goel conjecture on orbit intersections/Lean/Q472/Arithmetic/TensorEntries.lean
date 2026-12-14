import Q472.Arithmetic.Entries
import Q472.Arithmetic.Frame
import Q472.Arithmetic.TensorEigen
import Q472.Arithmetic.MatrixEigen
import Q472.Arithmetic.Reverse

/-!
# Simultaneous certificates without a normality hypothesis

The transpose of the multiplication matrix has eigenvalue σ(x) for
every embedding σ. Its tensor square minus the identity therefore has
all eigenvalues σ(x) times the conjugate of σ(x), minus one. A single
integer relation on the matrix supplies every required inverse relation.
-/

namespace Q472.Arithmetic.TensorEntries

open Q472.Arithmetic.Certificates

variable {K : Type*} [Field K] [NumberField K]

def matrix (F : Frame K) (x : K) : Matrix (Fin F.n) (Fin F.n) ℚ :=
  fun i j => F.coord (x * F.basis i) j

theorem eigen (F : Frame K) (x : K) (σ : K →+* ℂ) :
    ∃ v : Fin F.n → ℂ, v ≠ 0 ∧
      ∀ i, (∑ j, ((matrix F x i j) : ℂ) * v j) = σ x * v i := by
  refine ⟨fun i => σ (F.basis i), ?_, ?_⟩
  · intro h
    have hone := congrArg σ (F.expand 1)
    rw [map_sum, map_one] at hone
    apply (zero_ne_one : (0 : ℂ) ≠ 1)
    refine Eq.trans ?_ hone
    symm
    exact Finset.sum_eq_zero (fun i _ => by
      rw [map_mul, show σ (F.basis i) = 0 from congrFun h i, mul_zero])
  · intro i
    have he := congrArg σ (F.expand (x * F.basis i))
    simpa only [map_sum, map_mul, map_ratCast, matrix] using he

def coefficients (F : Frame K) (x : K) : List ℤ :=
  0 :: (MatrixSearch.find (TensorEigen.matrix (matrix F x))).reverse

theorem coefficients_spec (F : Frame K) (x : K) (σ : K →+* ℂ) :
    ExactField.Certified (coefficients F x) ((σ x * star (σ x) - 1)⁻¹) := by
  letI : Nonempty (Fin F.n) := ⟨⟨0, F.positive⟩⟩
  obtain ⟨v, hv, hve⟩ := eigen F x σ
  obtain ⟨w, hw, hwe⟩ := TensorEigen.eigen (matrix F x) v (σ x) hv hve
  exact Reverse.inverse (MatrixSearch.find_ne (TensorEigen.matrix (matrix F x)))
    (MatrixEigen.annihilate (TensorEigen.matrix (matrix F x)) w _ hw hwe)

variable [DecidableEq K]

def table (F : Frame K) (xs : List K) : List ℤ :=
  Entries.table [] xs ++ xs.flatMap (coefficients F)

theorem row_subset (F : Frame K) {x : K} {xs : List K} (hx : x ∈ xs) :
    Entries.row [] x ⊆ table F xs :=
  fun _ h => List.mem_append.mpr (Or.inl (Entries.row_subset hx h))

theorem upper_cert (F : Frame K) {x : K} {xs : List K} (hx : x ∈ xs) :
    Upper (Catalog.limit (table F xs)) x := by
  apply Compute.upper x
  intro c hc
  exact row_subset F hx (List.mem_append.mpr (Or.inl hc))

theorem lower_cert (F : Frame K) {x : Kˣ} {xs : List K} (hx : (x : K) ∈ xs) :
    Lower (Catalog.limit (table F xs)) x := by
  intro σ
  obtain ⟨f, hf, he, hc⟩ := coefficients_spec F (x : K) σ
  refine Catalog.annihilator f hf he ?_
  intro k hk
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨_, hx, hc k hk⟩))

theorem value_cert (F : Frame K) (σ : K →+* ℂ) {x : K} {xs : List K} (hx : x ∈ xs) :
    Annihilator (Catalog.limit (table F xs)) (σ x) := by
  refine ExactField.mapped (Compute.enlarge (Compute.certified x) ?_) σ
  intro c hc
  exact row_subset F hx (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hc))))

theorem inverse_cert (F : Frame K) (σ : K →+* ℂ) {x : K} {xs : List K} (hx : x ∈ xs) :
    Annihilator (Catalog.limit (table F xs)) ((σ x)⁻¹) := by
  rw [← map_inv₀]
  refine ExactField.mapped (Compute.enlarge (Compute.certified x⁻¹) ?_) σ
  intro c hc
  apply row_subset F hx
  simp only [Entries.row, List.mem_append]
  exact Or.inr (Or.inr (Or.inl hc))

theorem cross_cert (F : Frame K) {xs : List K} (σ : K →+* ℂ) {p : Polynomial K} {d : ℕ} (hd : p.natDegree ≤ d)
    (hc : ∀ k ≤ d, p.coeff k ∈ xs) :
    SafeTail.Cross σ (Catalog.limit (table F xs)) d p :=
  Catalog.cross _ σ p hd (fun k hk => upper_cert F (hc k hk))
    (fun k hk => value_cert F σ (hc k hk)) (fun k hk => inverse_cert F σ (hc k hk))

theorem data {I J : Type*} (F : Frame K) (σ : K →+* ℂ) {xs : List K}
    {d : ℕ} {a : I → Kˣ} {b : J → Kˣ} (i : I) (j : J)
    (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K)
    (hp : ∀ u v, (p u v).natDegree ≤ d) (hq : ∀ u v, (q u v).natDegree ≤ d)
    (hr : ∀ z, (r z).natDegree ≤ d)
    (h : Inputs.Covers xs d a b (fun u v => (p u v).coeff)
      (fun u v => (q u v).coeff) (fun z => (r z).coeff)) :
    SafeTail.Data σ (Catalog.limit (table F xs)) d a b i j p q r where
  left u := upper_cert F (h.left u)
  right v := upper_cert F (h.right v)
  first := lower_cert F (x := a i) (h.left i)
  second := lower_cert F (x := b j) (h.right j)
  leftRatio u v _ := lower_cert F (x := a u / a v) (h.leftRatio u v)
  rightRatio u v _ := lower_cert F (x := b u / b v) (h.rightRatio u v)
  firstCross u v := cross_cert F σ (hp u v) (h.first u v)
  secondCross u v := cross_cert F σ (hq u v) (h.second u v)
  degree := hr
  coeff z := Catalog.upper_coeff _ (r z) (hr z) (fun k hk => upper_cert F (h.encoded z k hk))

/-- The only run-time inputs are finite lists, represented field elements,
exact field coordinates, coefficient evaluators and natural bounds. -/
def square {I J : Type*} (F : Frame K) (us : List I) (vs : List J)
    (d w h t u : ℕ) (a : I → Kˣ) (b : J → Kˣ) (p q : I → J → ℕ → K)
    (r : I ⊕ J → ℕ → K) : ℕ :=
  Catalog.square (table F (Inputs.values us vs d a b p q r)) d w h t u

theorem bound_le {I J : Type*} [Fintype I] [Fintype J]
    (F : Frame K) (σ : K →+* ℂ) {us : List I} {vs : List J}
    (hu : ∀ i, i ∈ us) (hv : ∀ j, j ∈ vs)
    {d w h : ℕ} {a : I → Kˣ} {b : J → Kˣ} (i : I) (j : J)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K)
    (hp : ∀ u v, (p u v).natDegree ≤ d) (hq : ∀ u v, (q u v).natDegree ≤ d)
    (hd : ∀ z, (r z).natDegree ≤ d)
    (hw : Module.finrank ℚ K ≤ w) {H : ℝ} (hH : H ≤ (h : ℝ)) :
    Tail.bound σ a b i j p q r H ≤
      square F us vs d w h (Fintype.card I) (Fintype.card J) a b
        (fun u v => (p u v).coeff) (fun u v => (q u v).coeff) (fun z => (r z).coeff) := by
  have hc := Inputs.covers us vs d a b (fun u v => (p u v).coeff)
    (fun u v => (q u v).coeff) (fun z => (r z).coeff) hu hv
  exact SafeTail.bound_le (data F σ i j p q r hp hq hd hc) hw ha hb hl hr hH


end Q472.Arithmetic.TensorEntries
