import Q472.Arithmetic.BadBound
import Q472.Arithmetic.CostBound
import Q472.Arithmetic.GrowthBound
import Q472.Arithmetic.LowerBound

/-!
# An integer-only replacement for the exceptional square

B bounds the unnormalized logarithmic heights, A the complex norms and
inverse norms, w the field degree, d the polynomial degrees, L the
reciprocal slopes and h the fixed-field zero-sum constant. The code for
the square only receives natural numbers.
-/

namespace Q472.Arithmetic.Safe

def comparison (B d w L t u : ℕ) : ℕ :=
  max (CostBound.powers B d w u * L + 1) (CostBound.powers B d w t * L + 1)

def numerator (B d w h s : ℕ) : ℕ :=
  let e := s * CostBound.poly B d w
  h * (1 + (2 * s * B + 2 * e)) + e + e

def square (B A d w L h t u : ℕ) : ℕ :=
  let C := comparison B d w L t u
  max (Height.Threshold.bound C (numerator B d w h (t + u) * L))
    (C * ((A + d * A) * A + 1))

variable {K I J : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]

theorem numerator_le {P : Type*} (S : Places K P) (x : I ⊕ J → Kˣ)
    (r : I ⊕ J → Polynomial K) {B d w h : ℕ} {H : ℝ}
    (hw : _root_.Height.totalWeight K ≤ w) (hH : H ≤ (h : ℝ))
    (hd : ∀ z, (r z).natDegree ≤ d)
    (hh : ∀ z k, _root_.Height.logHeight₁ ((r z).coeff k) ≤ (B : ℝ))
    (hx : ∀ z, _root_.Height.logHeight₁ (x z : K) ≤ (B : ℝ)) :
    Assembly.numerator S x r H ≤
      (numerator B d w h (Fintype.card I + Fintype.card J) : ℝ) := by
  have hcoeff := CostBound.coeff_le r hw hd hh
  have hcost := BadBound.cost_le S x r hx hcoeff
  unfold Assembly.numerator
  rw [← Fintype.card_sum]
  simp only [numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  push_cast at hcoeff hcost
  exact add_le_add (add_le_add (mul_le_mul hH (add_le_add le_rfl hcost)
    (add_nonneg zero_le_one (BadBound.cost_nonneg S x r)) (Nat.cast_nonneg _))
    hcoeff) hcoeff

theorem bound_le (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K)
    {B A d w L h : ℕ} {H : ℝ}
    (hw : _root_.Height.totalWeight K ≤ w) (hH : H ≤ (h : ℝ))
    (hA : 1 ≤ A) (hL : 0 < L)
    (ha : ∀ u, _root_.Height.logHeight₁ (a u : K) ≤ (B : ℝ))
    (hb : ∀ v, _root_.Height.logHeight₁ (b v : K) ≤ (B : ℝ))
    (hai : 1 / (L : ℝ) ≤ Height.NumberField.height (a i))
    (hbj : 1 / (L : ℝ) ≤ Height.NumberField.height (b j))
    (hl : ∀ u v : I, u ≠ v → 1 / (L : ℝ) ≤ Height.NumberField.height (a u / a v))
    (hr : ∀ u v : J, u ≠ v → 1 / (L : ℝ) ≤ Height.NumberField.height (b u / b v))
    (hp : ∀ u v, (p u v).natDegree ≤ d) (hq : ∀ u v, (q u v).natDegree ≤ d)
    (hd : ∀ z, (r z).natDegree ≤ d)
    (hpp : ∀ u v k, _root_.Height.logHeight₁ ((p u v).coeff k) ≤ (B : ℝ))
    (hqq : ∀ u v k, _root_.Height.logHeight₁ ((q u v).coeff k) ≤ (B : ℝ))
    (hrr : ∀ z k, _root_.Height.logHeight₁ ((r z).coeff k) ≤ (B : ℝ))
    (hpn : ∀ u v k, ‖σ ((p u v).coeff k)‖ ≤ (A : ℝ))
    (hpin : ∀ u v k, ‖(σ ((p u v).coeff k))⁻¹‖ ≤ (A : ℝ))
    (hqn : ∀ u v k, ‖σ ((q u v).coeff k)‖ ≤ (A : ℝ))
    (hqin : ∀ u v k, ‖(σ ((q u v).coeff k))⁻¹‖ ≤ (A : ℝ)) :
    Tail.bound σ a b i j p q r H ≤ square B A d w L h (Fintype.card I) (Fintype.card J) := by
  have hcomp : Matching.comparison a b i j p q ≤
      comparison B d w L (Fintype.card I) (Fintype.card J) := by
    unfold Matching.comparison comparison
    exact max_le_max
      (LowerBound.compare_le (a i) (fun v => (b v : K)) (p i) hL hai
        (CostBound.powers_le (fun v => (b v : K)) (p i) hw (hp i) (hpp i) hb))
      (LowerBound.compare_le (b j) (fun u => (a u : K)) (fun u => q u j) hL hbj
        (CostBound.powers_le (fun u => (a u : K)) (fun u => q u j) hw
          (fun u => hq u j) (fun u => hqq u j) ha))
  have hx : ∀ z : I ⊕ J, _root_.Height.logHeight₁ ((Sum.elim a b z : Kˣ) : K) ≤ (B : ℝ) := by
    intro z
    cases z with
    | inl u => exact ha u
    | inr v => exact hb v
  have hnum := numerator_le (FinitePlaces.standard K) (Sum.elim a b) r hw hH hd hrr hx
  have hbound := LowerBound.bound_le (Sum.elim a b) hL hl hr hnum
  have hg := max_le (GrowthBound.growth_le σ p q hA hp hpn hpin hqin)
    (GrowthBound.growth_le σ q p hA hq hqn hqin hpin)
  unfold Tail.bound square
  refine max_le_max ?_ (Nat.mul_le_mul hcomp (Nat.add_le_add_right hg 1))
  unfold Height.Threshold.bound
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hcomp (Nat.add_le_add_right hbound 1))) _

end Q472.Arithmetic.Safe
