import Q472.Arithmetic.Compute
import Q472.Arithmetic.Inputs

/-!
# Generating the complete integer table

The list of endomorphisms is supplied by the finite representation of
the splitting field. The search itself uses the exact field operations
and equality. Correctness uses the covering property of the list.
-/

namespace Q472.Arithmetic.Entries

open Q472.Arithmetic.Compute Q472.Arithmetic.Certificates

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

def row (autos : List (K →ₐ[ℚ] K)) (x : K) : List ℤ :=
  upperEntries x ++ (annihilator x ++ (annihilator x⁻¹ ++
    autos.flatMap (fun τ => annihilator ((x * τ x - 1)⁻¹))))

def table (autos : List (K →ₐ[ℚ] K)) (xs : List K) : List ℤ :=
  xs.flatMap (row autos)

variable {autos : List (K →ₐ[ℚ] K)} {xs : List K}

theorem row_subset {x : K} (hx : x ∈ xs) : row autos x ⊆ table autos xs :=
  fun _ ht => List.mem_flatMap.mpr ⟨x, hx, ht⟩

theorem upper_cert {x : K} (hx : x ∈ xs) : Upper (Catalog.limit (table autos xs)) x := by
  apply Compute.upper x
  intro c hc
  exact row_subset hx (List.mem_append.mpr (Or.inl hc))

theorem value_cert (σ : K →+* ℂ) {x : K} (hx : x ∈ xs) :
    Annihilator (Catalog.limit (table autos xs)) (σ x) := by
  refine ExactField.mapped (enlarge (certified x) ?_) σ
  intro c hc
  exact row_subset hx (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hc))))

theorem inverse_cert (σ : K →+* ℂ) {x : K} (hx : x ∈ xs) :
    Annihilator (Catalog.limit (table autos xs)) ((σ x)⁻¹) := by
  rw [← map_inv₀]
  refine ExactField.mapped (enlarge (certified x⁻¹) ?_) σ
  intro c hc
  apply row_subset hx
  simp only [row, List.mem_append]
  exact Or.inr (Or.inr (Or.inl hc))

theorem lower_cert [Normal ℚ K] (hτ : ∀ τ, τ ∈ autos) {x : Kˣ} (hx : (x : K) ∈ xs) :
    Lower (Catalog.limit (table autos xs)) x := by
  apply ExactField.lower
  intro τ
  refine enlarge (certified _) ?_
  intro c hc
  apply row_subset hx
  simp only [row, List.mem_append]
  exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨τ, hτ τ, hc⟩)))

theorem cross_cert (σ : K →+* ℂ) {p : Polynomial K} {d : ℕ} (hd : p.natDegree ≤ d)
    (hc : ∀ k ≤ d, p.coeff k ∈ xs) :
    SafeTail.Cross σ (Catalog.limit (table autos xs)) d p :=
  Catalog.cross _ σ p hd (fun k hk => upper_cert (hc k hk))
    (fun k hk => value_cert σ (hc k hk)) (fun k hk => inverse_cert σ (hc k hk))

theorem data [Normal ℚ K] {I J : Type*} (σ : K →+* ℂ) (hτ : ∀ τ, τ ∈ autos)
    {d : ℕ} {a : I → Kˣ} {b : J → Kˣ} (i : I) (j : J)
    (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K)
    (hp : ∀ u v, (p u v).natDegree ≤ d) (hq : ∀ u v, (q u v).natDegree ≤ d)
    (hr : ∀ z, (r z).natDegree ≤ d)
    (h : Inputs.Covers xs d a b (fun u v => (p u v).coeff)
      (fun u v => (q u v).coeff) (fun z => (r z).coeff)) :
    SafeTail.Data σ (Catalog.limit (table autos xs)) d a b i j p q r where
  left u := upper_cert (h.left u)
  right v := upper_cert (h.right v)
  first := lower_cert hτ (x := a i) (h.left i)
  second := lower_cert hτ (x := b j) (h.right j)
  leftRatio u v _ := lower_cert hτ (x := a u / a v) (h.leftRatio u v)
  rightRatio u v _ := lower_cert hτ (x := b u / b v) (h.rightRatio u v)
  firstCross u v := cross_cert σ (hp u v) (h.first u v)
  secondCross u v := cross_cert σ (hq u v) (h.second u v)
  degree := hr
  coeff z := Catalog.upper_coeff _ (r z) (hr z) (fun k hk => upper_cert (h.encoded z k hk))

/-- The only run-time inputs are finite lists, represented field elements,
exact algebraic maps, coefficient evaluators and natural bounds. -/
def square {I J : Type*} (autos : List (K →ₐ[ℚ] K)) (us : List I) (vs : List J)
    (d w h t u : ℕ) (a : I → Kˣ) (b : J → Kˣ) (p q : I → J → ℕ → K)
    (r : I ⊕ J → ℕ → K) : ℕ :=
  Catalog.square (table autos (Inputs.values us vs d a b p q r)) d w h t u

theorem bound_le [Normal ℚ K] {I J : Type*} [Fintype I] [Fintype J]
    (σ : K →+* ℂ) (hτ : ∀ τ, τ ∈ autos) {us : List I} {vs : List J}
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
      square autos us vs d w h (Fintype.card I) (Fintype.card J) a b
        (fun u v => (p u v).coeff) (fun u v => (q u v).coeff) (fun z => (r z).coeff) := by
  have hc := Inputs.covers us vs d a b (fun u v => (p u v).coeff)
    (fun u v => (q u v).coeff) (fun z => (r z).coeff) hu hv
  exact SafeTail.bound_le (data σ hτ i j p q r hp hq hd hc) hw ha hb hl hr hH

end Q472.Arithmetic.Entries
