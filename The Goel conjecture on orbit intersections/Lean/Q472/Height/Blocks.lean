import Q472.Height.NumberField
import Q472.Pairing.Separation

/-!
# Number-field estimates on the actual minimal vanishing blocks

The coefficients are their values at the two current indices. They include
the minus sign on the right. Each value and base is nonzero. The height of
a coordinate ratio is compared to the projective height of the whole block
using Mathlib's projection theorem, with both heights divided by the degree.

The arithmetic inputs to repeated_bounds are stated separately below. In
particular the uniform projective height estimate for nondegenerate sums
and the estimate for their truncated radicals remain external.
-/

namespace Q472.Height.Blocks

variable {K : Type*} [Field K] [_root_.NumberField K]
variable {ι I J : Type*}

/-- The normalized height of the tuple indexed by the block, retaining
multiplicities even when some coordinate values coincide. -/
noncomputable def blockHeight (t : ι → Kˣ) (b : Finset ι) : ℝ :=
  _root_.Height.logHeight (fun i : ↥b => (t i.val : K)) / (Module.finrank ℚ K : ℝ)

theorem quotient_le_block (t : ι → Kˣ) (b : Finset ι) {i j : ι}
    (hi : i ∈ b) (hj : j ∈ b) :
    NumberField.height (t i / t j) ≤ blockHeight t b := by
  unfold NumberField.height blockHeight
  rw [Units.val_div_eq_div_val, _root_.Height.logHeight₁_div_eq_logHeight]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpair :
      (fun k : ↥b => (t k.val : K)) ∘ (![⟨i, hi⟩, ⟨j, hj⟩] : Fin 2 → ↥b) =
        ![(t i : K), (t j : K)] := by
    funext k
    fin_cases k <;> rfl
  rw [← hpair]
  exact _root_.Height.logHeight_comp_le _ _

/-- Signed terms after injective scalar encoding. -/
def terms (x p : I ⊕ J → Kˣ) (n m : ℕ) (z : I ⊕ J) : Kˣ :=
  p z * x z ^ (Sum.elim (fun _ : I => n) (fun _ : J => m) z)

/-- Nonempty vanishing blocks with no nonempty proper vanishing subblock. -/
def IsMinimal (t : ι → Kˣ) (b : Finset ι) : Prop :=
  b.Nonempty ∧ (∑ z ∈ b, (t z : K)) = 0 ∧
    ∀ a : Finset ι, a ⊆ b → a.Nonempty → (∑ z ∈ a, (t z : K)) = 0 → a = b

/-- The contribution of a single pair of terms with a common exponent. -/
theorem pair_le (x y p q : Kˣ) {k D : ℕ} {δ V W E L R H : ℝ}
    (hδ : 0 < δ) (hxy : δ ≤ NumberField.height (x / y))
    (hV : 0 ≤ V) (hL : 1 ≤ L)
    (hR : R ≤ W * L) (hH : H ≤ V * (1 + R))
    (hp : NumberField.height p ≤ E * L) (hq : NumberField.height q ≤ E * L)
    (hproj : NumberField.height ((p * x ^ k) / (q * y ^ k)) ≤ H)
    (hD : V * (1 + W) + E + E ≤ (D : ℝ) * δ) :
    (k : ℝ) ≤ (D : ℝ) * L := by
  have hterm := Ratio.ratio_bound (G := Kˣ) (NumberField.height (K := K))
    (NumberField.height_mul_le (K := K)) (NumberField.height_inv (K := K))
    (NumberField.height_pow (K := K)) x y p q k
  exact Threshold.scale hδ hxy hL hV hR hH hp hq
    (hterm.trans (add_le_add (add_le_add hproj le_rfl) le_rfl)) hD

/-- Every minimal block is tested at the actual signed scalar values.
The input R is the normalized radical of a block. Both global estimates
are needed only for minimal blocks. The root separation and coefficient
estimates are uniform over the two sides. -/
theorem repeated_bounds (x p : I ⊕ J → Kˣ) {n m D : ℕ}
    (R : Finset (I ⊕ J) → ℝ) {δ V W E : ℝ}
    (hδ : 0 < δ) (hV : 0 ≤ V)
    (hleft : ∀ i k : I, i ≠ k →
      δ ≤ NumberField.height (x (Sum.inl i) / x (Sum.inl k)))
    (hright : ∀ j k : J, j ≠ k →
      δ ≤ NumberField.height (x (Sum.inr j) / x (Sum.inr k)))
    (hp : ∀ z, NumberField.height (p z) ≤
      E * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hR : ∀ b, IsMinimal (terms x p n m) b →
      R b ≤ W * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hH : ∀ b, IsMinimal (terms x p n m) b →
      blockHeight (terms x p n m) b ≤ V * (1 + R b))
    (hD : V * (1 + W) + E + E ≤ (D : ℝ) * δ) :
    Q472.Pairing.Separation.RepeatedBounds
      (fun z => (terms x p n m z : K)) n m D := by
  intro b hne hz hmin
  have hb : IsMinimal (terms x p n m) b := ⟨hne, hz, hmin⟩
  have hL : 1 ≤ 1 + Real.log (((max n m : ℕ) : ℝ) + 2) := by
    apply le_add_of_nonneg_right
    apply Real.log_nonneg
    have hnonneg : 0 ≤ ((max n m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hnonneg]
  constructor
  · intro i k hi hk hik
    exact pair_le (k := n) _ _ _ _ hδ (hleft i k hik) hV hL
      (hR b hb) (hH b hb) (hp (Sum.inl i)) (hp (Sum.inl k))
      (quotient_le_block (terms x p n m) b hi hk) hD
  · intro j k hj hk hjk
    exact pair_le (k := m) _ _ _ _ hδ (hright j k hjk) hV hL
      (hR b hb) (hH b hb) (hp (Sum.inr j)) (hp (Sum.inr k))
      (quotient_le_block (terms x p n m) b hj hk) hD

/-- Move the result back through any encoding that reflects zero subsums.
For an injective additive map the required equivalence is
Q472.Pairing.Encoding.sum_zero_iff. -/
theorem transport {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {f : I ⊕ J → U} {g : I ⊕ J → V} {n m D : ℕ}
    (hzero : ∀ b : Finset (I ⊕ J), (∑ z ∈ b, f z) = 0 ↔ (∑ z ∈ b, g z) = 0)
    (h : Q472.Pairing.Separation.RepeatedBounds f n m D) :
    Q472.Pairing.Separation.RepeatedBounds g n m D := by
  intro b hne hz hmin
  exact h b hne ((hzero b).mpr hz)
    (fun a ha hne' hz' => hmin a ha hne' ((hzero a).mp hz'))

end Q472.Height.Blocks
