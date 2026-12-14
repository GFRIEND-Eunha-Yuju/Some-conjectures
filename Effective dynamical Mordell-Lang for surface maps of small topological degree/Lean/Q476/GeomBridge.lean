import Mathlib

/-!
# Triple graph intersections and the two orbit estimates

The projection formula on the graph supplies the six pairings below.
The height inputs are on the actual graphs. The implication about pairs
requires membership only for legal orbit segments ending in the exceptional
set. No extension to a total map on the surface is used.
-/

namespace Q476.GeomBridge

section Intersection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coefficient of the triple graph Hilbert polynomial. -/
theorem triple_graph_coefficient
    (pairing : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, pairing x y = pairing y x)
    (H₀ H₁ H₂ : V) (b a Hsq d₁ d₂ : ℝ)
    (p00 : pairing H₀ H₀ = Hsq)
    (p11 : pairing H₁ H₁ = b * Hsq)
    (p22 : pairing H₂ H₂ = b ^ 2 * Hsq)
    (p01 : pairing H₀ H₁ = d₁)
    (p02 : pairing H₀ H₂ = d₂)
    (p12 : pairing H₁ H₂ = b * d₁) :
    pairing (b • H₀ + H₁ + H₂) (b • H₀ + H₁ + H₂) / 2 -
        (a + 1) * pairing (b • H₀ + H₁ + H₂) H₁ =
      b * (d₂ - 2 * a * d₁ + (b - a - 1 / 2) * Hsq) := by
  have p10 : pairing H₁ H₀ = d₁ := (symm H₁ H₀).trans p01
  have p20 : pairing H₂ H₀ = d₂ := (symm H₂ H₀).trans p02
  have p21 : pairing H₂ H₁ = b * d₁ := (symm H₂ H₁).trans p12
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, p00, p11, p22, p01, p02, p12, p10, p20, p21]
  ring

/-- Positivity for the successive restrictions to the middle divisor. -/
theorem positive_coefficient
    (pairing : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, pairing x y = pairing y x)
    (H₀ H₁ H₂ : V) (b a Hsq d₁ d₂ : ℝ)
    (p00 : pairing H₀ H₀ = Hsq)
    (p11 : pairing H₁ H₁ = b * Hsq)
    (p22 : pairing H₂ H₂ = b ^ 2 * Hsq)
    (p01 : pairing H₀ H₁ = d₁)
    (p02 : pairing H₀ H₂ = d₂)
    (p12 : pairing H₁ H₂ = b * d₁)
    (hb : 0 < b) (search : 0 < d₂ - 2 * a * d₁ + (b - a - 1 / 2) * Hsq) :
    0 < pairing (b • H₀ + H₁ + H₂) (b • H₀ + H₁ + H₂) / 2 -
        (a + 1) * pairing (b • H₀ + H₁ + H₂) H₁ := by
  rw [triple_graph_coefficient pairing symm H₀ H₁ H₂ b a Hsq d₁ d₂
    p00 p11 p22 p01 p02 p12]
  exact mul_pos hb search

end Intersection

/-- An explicit bound on the search length for (4), independent of b. -/
theorem sufficient_length (D : ℕ) : D + 1 < 2 ^ (D + 1) := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [pow_succ]
    omega

section Estimates

variable {X : Type*}

/-- The projection of the exceptional triples is taken on the first factor. -/
def exceptional (target : Set X) (zeros : Set (X × X × X)) : Set X :=
  target ∪ Prod.fst '' zeros

theorem target_subset (target : Set X) (zeros : Set (X × X × X)) :
    target ⊆ exceptional target zeros := by
  exact fun _ hx => Or.inl hx

/-- The next two points can lie in the exceptional set. -/
theorem orbit_recurrence
    {height : X → ℝ} {x : ℕ → X} {target : Set X}
    {triples zeros : Set (X × X × X)} {b M : ℝ}
    (legal : ∀ i : ℕ, (x i, x (i+1), x (i+2)) ∈ triples)
    (cert : ∀ p q r : X, (p, q, r) ∈ triples → (p, q, r) ∉ zeros →
       (4*b + 2) * height q ≤ b * height p + height r + M) :
    ∀ i : ℕ, x i ∉ exceptional target zeros →
       (4*b + 2) * height (x (i+1)) - M ≤ height (x (i+2)) + b * height (x i) := by
  intro i hi
  have hzero : (x i, x (i+1), x (i+2)) ∉ zeros := by
    intro hz
    exact hi (Or.inr ⟨(x i, x (i+1), x (i+2)), hz, rfl⟩)
  rw [sub_le_iff_le_add, add_comm (height (x (i+2))) (b * height (x i))]
  exact cert _ _ _ (legal i) hzero

/-- The graph of returning pairs is formed after restriction to the legal
domain. The possible contracted components over indeterminacy points never
enter the proof. -/
theorem orbit_endpoint
    {height : X → ℝ} {x : ℕ → X} {E legal : Set X}
    {graph : Set (X × X)} {L : ℕ} {B C : ℝ}
    (regular : ∀ i : ℕ, x i ∈ legal)
    (segment : ∀ i : ℕ, x (i+L) ∈ E → (x i, x (i+L)) ∈ graph)
    (cert : ∀ p q : X, (p, q) ∈ graph → p ∈ legal → q ∈ E →
       height q ≤ B * height p + C) :
    ∀ i : ℕ, x (i+L) ∈ E → height (x (i+L)) ≤ B * height (x i) + C := by
  intro i hi
  exact cert _ _ (segment i hi) (regular i) hi

end Estimates

end Q476.GeomBridge
