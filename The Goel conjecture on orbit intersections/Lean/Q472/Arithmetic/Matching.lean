import Q472.Arithmetic.Readout
import Q472.Arithmetic.Assembly

/-!
# Matching from number-field coefficients and projections

Only the forward implication needs the exceptional square. The comparison
of indices is derived at a meeting by applying the two selected readers.
The bound depends on fixed polynomials, roots and the projective height
constant, and is independent of the evaluated coefficients.
-/

namespace Q472.Arithmetic.Matching

open Q472.Spectral Q472.Arithmetic.Readout Q472.Height.Blocks

variable {K I J V P : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V]

noncomputable def comparison (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (p q : I → J → Polynomial K) : ℕ :=
  max (Compare.bound (a i) (fun k => (b k : K)) (p i))
    (Compare.bound (b j) (fun k => (a k : K)) (fun k => q k j))

theorem from_polynomials (σ : K →+* ℂ) (S : Places K P)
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
    (hblock : ∀ s, IsMinimal (terms (Sum.elim a b) c n m) s →
      blockHeight (terms (Sum.elim a b) c n m) s ≤
        H * (1 + S.count (terms (Sum.elim a b) c n m) s))
    (hgt : Height.Threshold.bound (comparison a b i j p q)
      (Assembly.bound S (Sum.elim a b) r H) < max n m)
    (hcutN : ∀ u v, Linear.Growth.cutoff ((q u v).map σ) ((p u v).map σ) < (n : ℝ))
    (hcutM : ∀ u v, Linear.Growth.cutoff ((p u v).map σ) ((q u v).map σ) < (m : ℝ)) :
    (∑ u, term (roots σ a) x n u) = (∑ v, term (roots σ b) y m v) ↔
      ∃ e : I ≃ J, ∀ u, roots σ a u ^ n = roots σ b (e u) ^ m * L u (y (e u) 0) ∧
        L u (y (e u) 0) • x u n = y (e u) m := by
  constructor
  · intro he
    have he₁ := power_eq σ a b x y i (L i) (p i) (hx i n)
      (fun k hk => hx' i k hk n) (fun v => hp i v m) he
    have he₂ := power_eq σ b a y x j (M j) (fun k => q k j) (hy j m)
      (fun k hk => hy' j k hk m) (fun u => hq u j n) he.symm
    obtain ⟨hn, hm⟩ := Compare.indices_le (a i) (fun k => (b k : K)) (p i)
      (b j) (fun k => (a k : K)) (fun k => q k j) ha he₁ hb he₂
    have hC : 0 < comparison a b i j p q :=
      (Compare.bound_pos (a i) (fun k => (b k : K)) (p i)).trans_le (le_max_left _ _)
    have hrep := Assembly.repeated (n := n) (m := m) S (Sum.elim a b) c r
      hH hl hr hc hblock
    have hinj := term_injective σ a x L n (fun u => hx u n) (fun u v h => hx' u v h n)
    have hinj' := term_injective σ b y M m (fun v => hy v m) (fun u v h => hy' u v h m)
    exact (matching_ratios (roots_ne_zero σ a) (roots_ne_zero σ b) L M hx hy
      (fun u v => (p u v).map σ) (fun u v => (q u v).map σ)
      (fun u v k => (hp u v k).trans (Readout.eval_map σ (p u v) k).symm)
      (fun u v k => (hq u v k).trans (Readout.eval_map σ (q u v) k).symm)
      (fun z => (terms (Sum.elim a b) c n m z : K)) henc hinj hinj'
      hC hm hn hrep hgt hcutN hcutM).mp he
  · rintro ⟨e, h⟩
    calc
      _ = ∑ u, term (roots σ b) y m (e u) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        unfold term
        rw [(h u).1, mul_smul, (h u).2]
      _ = _ := e.sum_comp (term (roots σ b) y m)

end Q472.Arithmetic.Matching
