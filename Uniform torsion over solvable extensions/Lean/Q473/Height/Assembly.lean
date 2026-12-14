import Q473.Height.Contradiction
import Q473.Height.Escape
import Q473.Height.Regular
import Q473.Height.Places
import Q473.Height.Ratio
import Q473.Height.Sums

/-!
# From the fixed-field Jacobian bound to non-density

The data below keep the number field and its places abstract. The comparison
theorem uses the fixed-field Jacobian bound as an explicit external input.
Geometric inputs are the coordinate and chart data on a nonempty open,
regularity off proper closed sets, the local bound on regular ratios, and the
usual product formula, finite support, Northcott and rational function bounds.
-/

open Filter

namespace Q473.Height

/-- Numerical data attached to an atlas and a pluricanonical section.
The index types are the rational points, function field, number field,
places, charts, logarithmic coordinates and projective coordinates. -/
structure Atlas (P F k V A I D : Type*) [Field F] [Field k] where
  eval : F → P → k
  jac : A → F
  unitFn : A → I → F
  coord : D → F
  power : ℕ
  abv : V → k →*₀ ℝ
  penalty : V → (I → k) → ℝ
  weight : V → ℝ
  maxNorm : P → V → ℝ
  projectiveLog : P → V → ℝ
  scaleLog : P → V → ℝ
  places : P → Finset V
  bad : Finset V
  ratioBound : V → ℝ
  penaltyBound : V → ℝ
  scalarHeight : k → ℝ
  cost : ℝ → ℝ

namespace Atlas

variable {P F k V A I D : Type*} [Field F] [Field k]
    (atlas : Atlas P F k V A I D)

noncomputable def height (p : P) : ℝ :=
  ∑ᶠ v, atlas.weight v * atlas.projectiveLog p v

noncomputable def charge (p : P) (v : V) (a : A) : ℝ :=
  atlas.penalty v (fun j => atlas.eval (atlas.unitFn a j) p)

noncomputable def localTerm (p : P) (v : V) (a : A) : ℝ :=
  Real.log (atlas.abv v (atlas.eval (atlas.jac a) p)) - atlas.charge p v a

noncomputable def total (p : P) (sel : V → A) : ℝ :=
  ∑ᶠ v, atlas.weight v * atlas.localTerm p v (sel v)

noncomputable def allowance (v : V) : ℝ :=
  Real.log (atlas.ratioBound v) + (atlas.power : ℝ) * atlas.penaltyBound v

noncomputable def error : ℝ :=
  ∑ v ∈ atlas.bad, atlas.weight v * atlas.allowance v

/-- Geometric estimates for the regular ratios and the product formula. -/
structure LocalFacts (admissible : P → Prop) : Prop where
  positivePower : 0 < atlas.power
  jac_ne : ∀ a, atlas.jac a ≠ 0
  unit_ne : ∀ a j, atlas.unitFn a j ≠ 0
  positive : ∀ v x, x ≠ 0 → 0 < atlas.abv v x
  weight_nonneg : ∀ v, 0 ≤ atlas.weight v
  ratio_one_le : ∀ v, 1 ≤ atlas.ratioBound v
  penalty_nonneg : ∀ v, 0 ≤ atlas.penaltyBound v
  good : ∀ v, v ∉ atlas.bad → atlas.ratioBound v = 1 ∧ atlas.penaltyBound v = 0
  norm_pos : ∀ p, admissible p → ∀ v, 0 < atlas.maxNorm p v
  attained : ∀ p, admissible p → ∀ v, ∃ j,
    atlas.maxNorm p v = atlas.abv v (atlas.eval (atlas.coord j) p)
  regular_bounds : ∀ p, admissible p → ∀ v, ∃ a,
    atlas.charge p v a ≤ atlas.penaltyBound v ∧
    ∀ j, atlas.abv v (atlas.eval (atlas.coord j / atlas.jac a ^ atlas.power) p)
      ≤ atlas.ratioBound v
  scaling : ∀ p, admissible p → ∀ v,
    Real.log (atlas.maxNorm p v) = atlas.scaleLog p v + atlas.projectiveLog p v
  product_formula : ∀ p, admissible p → (∑ᶠ v, atlas.weight v * atlas.scaleLog p v) = 0
  support : ∀ p, admissible p → ∀ v, v ∉ atlas.places p →
    Real.log (atlas.maxNorm p v) = 0 ∧ atlas.projectiveLog p v = 0 ∧
      ∀ a, atlas.localTerm p v a = 0

/-- The fixed-field form of (1). -/
def FixedFieldJacobian : Prop :=
  ∀ (l : Ultrafilter ℕ) (u : ℕ → P),
    IsEval (l : Filter ℕ) (fun x i => atlas.eval x (u i)) →
    Tendsto (fun i => atlas.height (u i)) (l : Filter ℕ) atTop →
    (∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ C : ℝ → ℝ, ∀ᶠ i in (l : Filter ℕ), C (r i) * atlas.cost (r i) ≤ atlas.height (u i)) →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in (l : Filter ℕ),
      atlas.scalarHeight (atlas.eval x (u i)) ≤ C * atlas.height (u i)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (l : Filter ℕ),
      ∀ sel, atlas.total (u i) sel ≤ ε * atlas.height (u i)

variable {admissible : P → Prop}

/-- Local choice with a uniform allowance. -/
theorem choose_chart (facts : atlas.LocalFacts admissible) {p : P} (hp : admissible p)
    (hjac : ∀ a, atlas.eval (atlas.jac a) p ≠ 0)
    (hratio : ∀ a j, atlas.eval (atlas.coord j / atlas.jac a ^ atlas.power) p =
      atlas.eval (atlas.coord j) p / atlas.eval (atlas.jac a) p ^ atlas.power) (v : V) :
    ∃ a, Real.log (atlas.maxNorm p v) ≤
      (atlas.power : ℝ) * atlas.localTerm p v a + atlas.allowance v := by
  obtain ⟨a, hpBound, hBounds⟩ := facts.regular_bounds p hp v
  obtain ⟨j, hj⟩ := facts.attained p hp v
  have hr := hBounds j
  rw [hratio a j] at hr
  have hJ := facts.positive v _ (hjac a)
  have hC := lt_of_lt_of_le zero_lt_one (facts.ratio_one_le v)
  exact ⟨a, log_le_jacobian_with_penalty (facts.norm_pos p hp v) hC hJ
    (le_pow_of_ratio (atlas.abv v) hj hJ hr) hpBound⟩

theorem height_lower (facts : atlas.LocalFacts admissible) {p : P} (hp : admissible p)
    (hjac : ∀ a, atlas.eval (atlas.jac a) p ≠ 0)
    (hratio : ∀ a j, atlas.eval (atlas.coord j / atlas.jac a ^ atlas.power) p =
      atlas.eval (atlas.coord j) p / atlas.eval (atlas.jac a) p ^ atlas.power) :
    ∃ sel, atlas.height p ≤ (atlas.power : ℝ) * atlas.total p sel + atlas.error := by
  choose sel hsel using atlas.choose_chart facts hp hjac hratio
  have hn (v : V) : 0 ≤ atlas.allowance v :=
    add_nonneg (Real.log_nonneg (facts.ratio_one_le v))
      (mul_nonneg (Nat.cast_nonneg _) (facts.penalty_nonneg v))
  have hz (v : V) (hv : v ∉ atlas.bad) : atlas.allowance v = 0 := by
    simp only [allowance, (facts.good v hv).1, (facts.good v hv).2, Real.log_one,
      mul_zero, add_zero]
  have hfinite := facts.support p hp
  refine ⟨sel, ?_⟩
  unfold height
  rw [← weighted_finsum_scale (atlas.places p) (atlas.places p) atlas.weight
    (fun v => Real.log (atlas.maxNorm p v)) (atlas.projectiveLog p) (atlas.scaleLog p)
    (fun v hv => (hfinite v hv).1) (fun v hv => (hfinite v hv).2.1)
    (facts.scaling p hp) (facts.product_formula p hp)]
  exact weighted_finsum_le (atlas.places p) atlas.bad atlas.weight
    (fun v => Real.log (atlas.maxNorm p v)) (fun v => atlas.localTerm p v (sel v))
    atlas.allowance (atlas.power : ℝ) facts.weight_nonneg hn hz
    (fun v hv => (hfinite v hv).1) (fun v hv => (hfinite v hv).2.2 (sel v))
    (fun v _ => hsel v)

variable [Finite A] [Finite I] [Finite D]

/-- No sequence of admissible points can satisfy all evaluation and height
conditions for the fixed-field theorem. -/
theorem no_sequence (facts : atlas.LocalFacts admissible) (jacobian : atlas.FixedFieldJacobian)
    (l : Ultrafilter ℕ) (u : ℕ → P) (hu : ∀ i, admissible (u i))
    (heval : IsEval (l : Filter ℕ) (fun x i => atlas.eval x (u i)))
    (hlim : Tendsto (fun i => atlas.height (u i)) (l : Filter ℕ) atTop)
    (hgrowth : ∀ x, ∃ degree error : ℝ, ∀ᶠ i in (l : Filter ℕ),
      atlas.scalarHeight (atlas.eval x (u i)) ≤ degree * atlas.height (u i) + error) :
    False := by
  have hupper := jacobian l u heval hlim (fixed_field_cost hlim atlas.cost) (by
    intro x
    obtain ⟨d, c, h⟩ := hgrowth x
    exact absorb_height_constant hlim h)
  refine pluricanonical_contradiction hlim (Nat.cast_pos.mpr facts.positivePower)
    (fun i => atlas.total (u i)) atlas.error ?_ hupper
  filter_upwards [heval.charts atlas.unitFn facts.unit_ne atlas.jac facts.jac_ne
    atlas.coord atlas.power] with i hi
  exact atlas.height_lower facts (hu i) (fun a => (hi a).1) (fun a => (hi a).2.2)

/-- Deduce non-density from the explicit local and arithmetic inputs.
The excluded locus for each function can include poles as well as the
zero set of a chosen denominator in a homogeneous presentation. -/
theorem not_dense [Countable F] {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [Nontrivial X] (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (northcott : ∀ B : ℝ, {p | atlas.height p ≤ B}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (facts : atlas.LocalFacts (fun p => point p ∈ U))
    (jacobian : atlas.FixedFieldJacobian)
    (badLocus : F → Set X) (closed : ∀ x, IsClosed (badLocus x))
    (proper : ∀ x, badLocus x ≠ Set.univ)
    (regular : RegularEval (fun x p => point p ∉ badLocus x) atlas.eval)
    (growth : ∀ x, ∃ degree error : ℝ, ∀ p, point p ∉ badLocus x →
      atlas.scalarHeight (atlas.eval x p) ≤ degree * atlas.height p + error) :
    ¬ DenseRange point := by
  intro hdense
  obtain ⟨u, hu, havoid, _, hlim⟩ := exists_escaping_sequence hdense closedPoint
    atlas.height northcott hU hne badLocus closed proper
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hreg (x : F) : ∀ᶠ i in (l : Filter ℕ), point (u i) ∉ badLocus x :=
    (havoid x).filter_mono hl
  refine atlas.no_sequence facts jacobian l u hu (regular.isEval u hreg)
    (hlim.mono_left hl) ?_
  intro x
  obtain ⟨d, c, h⟩ := growth x
  exact ⟨d, c, (hreg x).mono fun i hi => h (u i) hi⟩

end Atlas

end Q473.Height
