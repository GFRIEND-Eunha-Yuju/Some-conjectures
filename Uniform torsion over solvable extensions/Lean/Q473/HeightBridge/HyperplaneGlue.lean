import Q473.HeightBridge.Growth

/-!
# Gluing twisted sections on a Cartier hyperplane

All coefficients on overlaps are taken modulo the actual local equation.
The compatibility calculation uses multiplication only, so it also holds
on nonreduced hyperplanes.
-/

namespace Q473.Height.LineAtlas

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k F A : Type} [Field k] [Field F] [Algebra k F]

/-- A map respecting two principal ideals descends to their quotients. -/
private def principalRestriction {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (x : R) (y : S) (h : y ∣ φ x) :
    (R ⧸ Ideal.span ({x} : Set R)) →ₐ[k] (S ⧸ Ideal.span ({y} : Set S)) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp φ) (by
    intro z hz
    change Ideal.Quotient.mk (Ideal.span ({y} : Set S)) (φ z) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul]
    exact h.trans (dvd_mul_right _ _))

variable (L : LineAtlas k F A) (σ : ↥L.Hyper)

/-- Use the frame of a on the overlap. The other equation differs by
the unit H(a)/H(b). -/
def overlapEquation (a b : A) : ↥(L.overlap a b) :=
  Subalgebra.inclusion (L.left a b) (L.equation σ a)

abbrev overlapIdeal (a b : A) : Ideal ↥(L.overlap a b) :=
  Ideal.span {L.overlapEquation σ a b}

abbrev hyperplaneOverlap (a b : A) := ↥(L.overlap a b) ⧸ L.overlapIdeal σ a b

def hyperTransition (a b : A) : ↥(L.overlap a b) :=
  ⟨L.H a / L.H b, (L.H_unit a b).1⟩

def canonicalTransition (a b : A) : ↥(L.overlap a b) :=
  ⟨L.J a / L.J b, (L.J_unit a b).1⟩

theorem equation_transition (a b : A) :
    Subalgebra.inclusion (L.right a b) (L.equation σ b) =
      L.overlapEquation σ a b * L.hyperTransition a b := by
  apply Subtype.ext
  change σ.val / L.H b = σ.val / L.H a * (L.H a / L.H b)
  rw [← mul_div_assoc, div_mul_cancel₀ _ (L.H_ne a)]

def overlapLeft (a b : A) : L.hyperplaneRing σ a →ₐ[k] L.hyperplaneOverlap σ a b :=
  principalRestriction (Subalgebra.inclusion (L.left a b)) (L.equation σ a)
    (L.overlapEquation σ a b) (dvd_refl _)

def overlapRight (a b : A) : L.hyperplaneRing σ b →ₐ[k] L.hyperplaneOverlap σ a b :=
  principalRestriction (Subalgebra.inclusion (L.right a b)) (L.equation σ b)
    (L.overlapEquation σ a b) ⟨_, L.equation_transition σ a b⟩

def hyperRatio (a b : A) : L.hyperplaneOverlap σ a b :=
  Ideal.Quotient.mk (L.overlapIdeal σ a b) (L.hyperTransition a b)

def canonicalRatio (a b : A) : L.hyperplaneOverlap σ a b :=
  Ideal.Quotient.mk (L.overlapIdeal σ a b) (L.canonicalTransition a b)

theorem reduced_transition (m : ℕ) (s : ↥(L.V m)) (a b : A) :
    L.overlapRight σ a b (L.reduceSection σ m b s) =
      L.overlapLeft σ a b (L.reduceSection σ m a s) * L.canonicalRatio σ a b ^ m := by
  have he : Subalgebra.inclusion (L.right a b) (L.localizeSection m b s) =
      Subalgebra.inclusion (L.left a b) (L.localizeSection m a s) *
        L.canonicalTransition a b ^ m := by
    apply Subtype.ext
    change s.val / L.J b ^ m = s.val / L.J a ^ m * (L.J a / L.J b) ^ m
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero m (L.J_ne a))]
  have hr := congrArg (Ideal.Quotient.mk (L.overlapIdeal σ a b)) he
  rw [map_mul, map_pow] at hr
  exact hr

/-- Local sections of O(dH) on the hyperplane, glued on every overlap. -/
def hyperplaneSections (d : ℕ) : Submodule k (∀ a, L.hyperplaneRing σ a) where
  carrier := {v | ∀ a b, L.overlapRight σ a b (v b) =
    L.overlapLeft σ a b (v a) * L.hyperRatio σ a b ^ d}
  zero_mem' := by
    intro a b
    simp only [Pi.zero_apply, map_zero, zero_mul]
  add_mem' := by
    intro v w hv hw a b
    simp only [Pi.add_apply, map_add, hv a b, hw a b, add_mul]
  smul_mem' := by
    intro c v hv a b
    simp only [Pi.smul_apply, map_smul, hv a b, smul_mul_assoc]

/-- Coefficients of a section of O(qH) tensor the inverse canonical
bundle on the hyperplane. The transition factor for K is moved to the
left before reducing modulo the hyperplane equation. -/
def TwistCompatible (q : ℕ) (u : ∀ a, L.hyperplaneRing σ a) : Prop :=
  ∀ a b, L.overlapRight σ a b (u b) * L.canonicalRatio σ a b =
    L.overlapLeft σ a b (u a) * L.hyperRatio σ a b ^ q

private theorem twist_mul {R : Type} [CommRing R] (v w j h s : R) (q m : ℕ)
    (hu : v * j = w * h ^ q) :
    v ^ m * (s * j ^ m) = w ^ m * s * h ^ (q * m) := by
  calc
    _ = (v * j) ^ m * s := by rw [mul_pow]; ac_rfl
    _ = _ := by rw [hu, mul_pow, pow_mul]; ac_rfl

theorem glued_products {q : ℕ} {u : ∀ a, L.hyperplaneRing σ a}
    (hu : L.TwistCompatible σ q u) (m : ℕ) (s : ↥(L.V m)) :
    (fun a => u a ^ m * L.reduceSection σ m a s) ∈ L.hyperplaneSections σ (q * m) := by
  intro a b
  simp only [map_mul, map_pow, L.reduced_transition σ m s a b]
  exact twist_mul _ _ _ _ _ q m (hu a b)

/-- The geometric inputs now refer only to the fixed glued spaces and
the existence of a compatible section avoiding all associated points. -/
def HyperplaneHilbert (n : ℕ) : Prop :=
  (∃ q : ℕ, 0 < q ∧ ∃ u : ∀ a, L.hyperplaneRing σ a, L.TwistCompatible σ q u ∧
    ∀ a, Function.Injective (fun z : L.hyperplaneRing σ a => u a * z)) ∧
  (∀ d, FiniteDimensional k ↥(L.hyperplaneSections σ d)) ∧
  ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
    (Module.finrank k ↥(L.hyperplaneSections σ d) : ℝ) ≤ P.eval (d : ℝ)

theorem hyperplaneTwist_of_hilbert (n : ℕ) (h : L.HyperplaneHilbert σ n) :
    Nonempty (L.HyperplaneTwist σ n) := by
  obtain ⟨⟨q, hq, u, hu, hreg⟩, hfinite, P, hd, hpoly⟩ := h
  exact ⟨⟨q, hq, u, hreg, L.hyperplaneSections σ, hfinite,
    L.glued_products σ hu, P, hd, hpoly⟩⟩

end

end Q473.Height.LineAtlas
