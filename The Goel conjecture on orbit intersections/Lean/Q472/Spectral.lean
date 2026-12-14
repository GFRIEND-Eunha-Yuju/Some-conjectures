import Q472.Height.Blocks
import Q472.Linear.Pair

/-!
The exponential case. An injective additive encoding lets the arithmetic
estimates act on a scalar sum. Matching is then undone in the original
vector space. The two cross-polynomials give fixed ratios for all pairs.
-/

namespace Q472.Spectral

open Q472.Pairing

variable {I J V W : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W]

noncomputable def term (a : I → ℂ) (x : I → ℕ → V) (n : ℕ) (i : I) : V :=
  a i ^ n • x i n

omit [Fintype I] in
theorem term_ne_zero {a : I → ℂ} {x : I → ℕ → V}
    (ha : ∀ i, a i ≠ 0) (L : I → V →ₗ[ℂ] ℂ)
    (hx : ∀ i n, L i (x i n) = 1) (n : ℕ) (i : I) : term a x n i ≠ 0 := by
  intro h
  have eq := congrArg (L i) h
  simp only [term, map_smul, hx i n, smul_eq_mul, mul_one, map_zero] at eq
  exact pow_ne_zero n (ha i) eq

/-- Only compare the vanishing of finite subsums. The number field
encoding need not be defined on every complex vector. -/
theorem matching_ratios {a : I → ℂ} {b : J → ℂ} {x : I → ℕ → V} {y : J → ℕ → V}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (L : I → V →ₗ[ℂ] ℂ) (M : J → V →ₗ[ℂ] ℂ)
    (hx : ∀ i n, L i (x i n) = 1) (hy : ∀ j m, M j (y j m) = 1)
    (p q : I → J → Polynomial ℂ)
    (hp : ∀ i j (m : ℕ), L i (y j m) = (p i j).eval (m : ℂ))
    (hq : ∀ i j (n : ℕ), M j (x i n) = (q i j).eval (n : ℂ))
    {n m C D : ℕ} (encoded : I ⊕ J → W)
    (henc : ∀ s : Finset (I ⊕ J),
      (∑ z ∈ s, Matching.signed (term a x n) (term b y m) z) = 0 ↔
        (∑ z ∈ s, encoded z) = 0)
    (hil : Function.Injective (term a x n))
    (hir : Function.Injective (term b y m))
    (hC : 0 < C) (hm : m ≤ C * (n + 1)) (hn : n ≤ C * (m + 1))
    (hrep : Separation.RepeatedBounds encoded n m D)
    (hgt : Height.Threshold.bound C D < max n m)
    (hcutN : ∀ i j, Linear.Growth.cutoff (q i j) (p i j) < (n : ℝ))
    (hcutM : ∀ i j, Linear.Growth.cutoff (p i j) (q i j) < (m : ℝ)) :
    (∑ i, term a x n i) = (∑ j, term b y m j) ↔
      ∃ e : I ≃ J, ∀ i, a i ^ n = b (e i) ^ m * L i (y (e i) 0) ∧
        L i (y (e i) 0) • x i n = y (e i) m := by
  have sep := Separation.separated_of_gt hC hm hn
    (Height.Blocks.transport (fun s => (henc s).symm) hrep) hgt
  rw [Matching.sum_eq_iff_matching _ _ (AddMonoidHom.id V) Function.injective_id (term_ne_zero ha L hx n)
    (term_ne_zero hb M hy m) hil hir sep]
  refine exists_congr fun e => forall_congr' fun i => ?_
  exact Linear.Pair.reduction_at (ha i) (hb (e i)) (x i) (y (e i)) (L i) (M (e i))
    (hx i) (hy (e i)) (p i (e i)) (q i (e i)) (hp i (e i)) (hq i (e i))
    n m (hcutN i (e i)) (hcutM i (e i))

open Height.Blocks

/-- Section 3. Start from bounds for the projective heights and radicals
of the encoded blocks. The conclusion is a matching by constant ratios,
without a prior choice of any matching or of any vanishing partition. -/
theorem from_heights {K : Type*} [Field K] [NumberField K]
    {a : I → ℂ} {b : J → ℂ} {x : I → ℕ → V} {y : J → ℕ → V}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (L : I → V →ₗ[ℂ] ℂ) (M : J → V →ₗ[ℂ] ℂ)
    (hx : ∀ i n, L i (x i n) = 1) (hy : ∀ j m, M j (y j m) = 1)
    (p q : I → J → Polynomial ℂ)
    (hp : ∀ i j (m : ℕ), L i (y j m) = (p i j).eval (m : ℂ))
    (hq : ∀ i j (n : ℕ), M j (x i n) = (q i j).eval (n : ℂ))
    {n m C D : ℕ} (base coeff : I ⊕ J → Kˣ)
    (henc : ∀ s : Finset (I ⊕ J),
      (∑ z ∈ s, Matching.signed (term a x n) (term b y m) z) = 0 ↔
        (∑ z ∈ s, (terms base coeff n m z : K)) = 0)
    (hil : Function.Injective (term a x n)) (hir : Function.Injective (term b y m))
    (hC : 0 < C) (hm : m ≤ C * (n + 1)) (hn : n ≤ C * (m + 1))
    (rad : Finset (I ⊕ J) → ℝ) {δ H R E : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    (hleft : ∀ i k : I, i ≠ k →
      δ ≤ Height.NumberField.height (base (Sum.inl i) / base (Sum.inl k)))
    (hright : ∀ j k : J, j ≠ k →
      δ ≤ Height.NumberField.height (base (Sum.inr j) / base (Sum.inr k)))
    (hcoeff : ∀ z, Height.NumberField.height (coeff z) ≤
      E * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hrad : ∀ s, IsMinimal (terms base coeff n m) s →
      rad s ≤ R * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hblock : ∀ s, IsMinimal (terms base coeff n m) s →
      blockHeight (terms base coeff n m) s ≤ H * (1 + rad s))
    (hD : H * (1 + R) + E + E ≤ (D : ℝ) * δ)
    (hgt : Height.Threshold.bound C D < max n m)
    (hcutN : ∀ i j, Linear.Growth.cutoff (q i j) (p i j) < (n : ℝ))
    (hcutM : ∀ i j, Linear.Growth.cutoff (p i j) (q i j) < (m : ℝ)) :
    (∑ i, term a x n i) = (∑ j, term b y m j) ↔
      ∃ e : I ≃ J, ∀ i, a i ^ n = b (e i) ^ m * L i (y (e i) 0) ∧
        L i (y (e i) 0) • x i n = y (e i) m := by
  have hrep := repeated_bounds (n := n) (m := m) (D := D) base coeff rad
    hδ hH hleft hright hcoeff hrad hblock hD
  exact matching_ratios ha hb L M hx hy p q hp hq
    (fun z => (terms base coeff n m z : K)) henc hil hir hC hm hn hrep hgt hcutN hcutM

end Q472.Spectral
