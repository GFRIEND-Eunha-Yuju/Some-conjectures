import Q472.Arithmetic.FinitePlaces
import Q472.Arithmetic.Matching

/-!
# A single exceptional square for all pairs and both growth tests

The square is specified entirely by fixed data. Its side is a mathematical
integer bound, so certified upper bounds may replace its real ceilings.
-/

namespace Q472.Arithmetic.Tail

open Q472.Spectral Q472.Arithmetic.Readout Q472.Height.Blocks

variable {K I J V : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V]

noncomputable def growth (σ : K →+* ℂ) (p q : I → J → Polynomial K) : ℕ :=
  (Finset.univ : Finset (I × J)).sup (fun z =>
    ⌈Linear.Growth.cutoff ((p z.1 z.2).map σ) ((q z.1 z.2).map σ)⌉₊)

private theorem le_sup_ceil {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    f a ≤ ((Finset.univ.sup (fun z => ⌈f z⌉₊) : ℕ) : ℝ) := by
  have h : ⌈f a⌉₊ ≤ (Finset.univ : Finset α).sup (fun z => ⌈f z⌉₊) :=
    Finset.le_sup (f := fun z => ⌈f z⌉₊) (Finset.mem_univ a)
  exact (Nat.le_ceil (f a)).trans (Nat.cast_le.mpr h)

theorem growth_le (σ : K →+* ℂ) (p q : I → J → Polynomial K) (u : I) (v : J) :
    Linear.Growth.cutoff ((p u v).map σ) ((q u v).map σ) ≤ (growth σ p q : ℝ) := by
  exact le_sup_ceil (fun z : I × J =>
    Linear.Growth.cutoff ((p z.1 z.2).map σ) ((q z.1 z.2).map σ)) (u, v)

noncomputable def bound (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ)
    (i : I) (j : J) (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K)
    (H : ℝ) : ℕ :=
  max (Height.Threshold.bound (Matching.comparison a b i j p q)
      (Assembly.bound (FinitePlaces.standard K) (Sum.elim a b) r H))
    (Matching.comparison a b i j p q * (max (growth σ p q) (growth σ q p) + 1))

/-- Once the maximum lies beyond the square, both cross-polynomial
cutoffs and the separation bound hold at any meeting. -/
theorem matching (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (x : I → ℕ → V) (y : J → ℕ → V)
    (L : I → V →ₗ[ℂ] ℂ) (M : J → V →ₗ[ℂ] ℂ)
    (hx : ∀ u k, L u (x u k) = 1) (hy : ∀ v k, M v (y v k) = 1)
    (hx' : ∀ u v, v ≠ u → ∀ k, L u (x v k) = 0)
    (hy' : ∀ u v, v ≠ u → ∀ k, M u (y v k) = 0)
    (p q : I → J → Polynomial K)
    (hp : ∀ u v (k : ℕ), L u (y v k) = σ ((p u v).eval (k : K)))
    (hq : ∀ u v (k : ℕ), M v (x u k) = σ ((q u v).eval (k : K)))
    {n m : ℕ} (r : I ⊕ J → Polynomial K) (c : I ⊕ J → Kˣ)
    (hc : ∀ z, ∃ k ≤ max n m, (c z : K) = (r z).eval (k : K))
    (henc : ∀ s : Finset (I ⊕ J),
      (∑ z ∈ s, Q472.Pairing.Matching.signed
        (term (roots σ a) x n) (term (roots σ b) y m) z) = 0 ↔
        (∑ z ∈ s, (terms (Sum.elim a b) c n m z : K)) = 0)
    {H : ℝ} (hH : 0 ≤ H)
    (hblock : ∀ (t : I ⊕ J → Kˣ) s, IsMinimal t s →
      blockHeight t s ≤ H * (1 + (FinitePlaces.standard K).count t s))
    (hgt : bound σ a b i j p q r H < max n m) :
    (∑ u, term (roots σ a) x n u) = (∑ v, term (roots σ b) y m v) ↔
      ∃ e : I ≃ J, ∀ u, roots σ a u ^ n = roots σ b (e u) ^ m * L u (y (e u) 0) ∧
        L u (y (e u) 0) • x u n = y (e u) m := by
  constructor
  · intro he
    have he₁ := power_eq σ a b x y i (L i) (p i) (hx i n)
      (fun k hk => hx' i k hk n) (fun v => hp i v m) he
    have he₂ := power_eq σ b a y x j (M j) (fun k => q k j) (hy j m)
      (fun k hk => hy' j k hk m) (fun u => hq u j n) he.symm
    have hcmax : max n m ≤ Matching.comparison a b i j p q * (min n m + 1) :=
      Compare.max_index_le (a i) (fun k => (b k : K)) (p i)
        (b j) (fun k => (a k : K)) (fun k => q k j) ha he₁ hb he₂
    unfold bound at hgt
    obtain ⟨hsep, hlarge⟩ := max_lt_iff.mp hgt
    have hsmall : max (growth σ p q) (growth σ q p) < min n m := by
      by_contra! h
      exact (not_le.mpr hlarge) (hcmax.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)))
    have hn : growth σ q p < n :=
      ((le_max_right _ _).trans_lt hsmall).trans_le (min_le_left _ _)
    have hm : growth σ p q < m :=
      ((le_max_left _ _).trans_lt hsmall).trans_le (min_le_right _ _)
    exact (Matching.from_polynomials σ (FinitePlaces.standard K) a b i j ha hb hl hr
      x y L M hx hy hx' hy' p q hp hq r c hc henc hH (hblock _) hsep
      (fun u v => (growth_le σ q p u v).trans_lt (Nat.cast_lt.mpr hn))
      (fun u v => (growth_le σ p q u v).trans_lt (Nat.cast_lt.mpr hm))).mp he
  · rintro ⟨e, h⟩
    calc
      _ = ∑ u, term (roots σ b) y m (e u) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        unfold term
        rw [(h u).1, mul_smul, (h u).2]
      _ = _ := e.sum_comp (term (roots σ b) y m)

end Q472.Arithmetic.Tail
