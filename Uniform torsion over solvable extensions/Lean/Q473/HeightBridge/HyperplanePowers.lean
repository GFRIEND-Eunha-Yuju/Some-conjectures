import Q473.HeightBridge.HyperplaneAvoidance

/-! # Raising separate twist degrees to one common degree -/

namespace Q473.Height.LineAtlas

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k F A : Type} [Field k] [Field F] [Algebra k F]
    (L : LineAtlas k F A) (σ : ↥L.Hyper)

/-- The coefficient of a global hyperplane section, restricted to the divisor. -/
def coordinateResidue (x : ↥L.Hyper) (a : A) : L.hyperplaneRing σ a :=
  Ideal.Quotient.mk _ (L.equation x a)

theorem coordinateResidue_transition (x : ↥L.Hyper) (a b : A) :
    L.overlapRight σ a b (L.coordinateResidue σ x b) =
      L.overlapLeft σ a b (L.coordinateResidue σ x a) * L.hyperRatio σ a b := by
  have hr := congrArg (Ideal.Quotient.mk (L.overlapIdeal σ a b))
    (L.equation_transition x a b)
  rw [map_mul] at hr
  exact hr

theorem coordinateResidue_one (a : A) (ha : L.H a ∈ L.Hyper) :
    L.coordinateResidue σ ⟨L.H a, ha⟩ a = 1 := by
  have he : L.equation ⟨L.H a, ha⟩ a = 1 := by
    apply Subtype.ext
    exact div_self (L.H_ne a)
  rw [coordinateResidue, he, map_one]

private theorem raise_identity {R : Type} [CommRing R] (x y c j h : R) (q d : ℕ)
    (hxy : x * j = y * h ^ q) :
    x * (c * h) ^ d * j = y * c ^ d * h ^ (q + d) := by
  calc
    _ = x * j * (c * h) ^ d := by ac_rfl
    _ = _ := by rw [hxy, mul_pow, pow_add]; ring

/-- Multiplication by an ordinary coordinate preserves compatibility and
raises the twist exponent. -/
theorem raise_twist {q : ℕ} {u : ∀ a, L.hyperplaneRing σ a}
    (hu : L.TwistCompatible σ q u) (x : ↥L.Hyper) (d : ℕ) :
    L.TwistCompatible σ (q + d) (fun a => u a * L.coordinateResidue σ x a ^ d) := by
  intro a b
  simp only [map_mul, map_pow, L.coordinateResidue_transition σ x a b]
  exact raise_identity _ _ _ _ _ q d (hu a b)

/-- Both the section and the exponent may depend on the associated point. -/
def PointwiseGeneration : Prop :=
  ∀ a, ∀ P ∈ associatedPrimes (L.hyperplaneRing σ a) (L.hyperplaneRing σ a),
    ∃ q : ℕ, ∃ u : ∀ b, L.hyperplaneRing σ b, L.TwistCompatible σ q u ∧ u a ∉ P

private theorem finite_primes_self (R : Type) [CommRing R] [IsNoetherianRing R] :
    Finite ↥(associatedPrimes R R) :=
  Set.finite_coe_iff.mpr (associatedPrimes.finite R R)

theorem common_power [Finite A]
    (hnoeth : ∀ a, IsNoetherianRing (L.hyperplaneRing σ a))
    (hglobal : ∀ a, L.H a ∈ L.Hyper) (hgen : L.PointwiseGeneration σ) :
    ∃ q : ℕ, 0 < q ∧ L.GeneratedAtAssociated σ q := by
  classical
  let _ : ∀ a, IsNoetherianRing (L.hyperplaneRing σ a) := hnoeth
  let primes := fun a => associatedPrimes (L.hyperplaneRing σ a) (L.hyperplaneRing σ a)
  let _ : ∀ a, Finite ↥(primes a) :=
    fun a => finite_primes_self (L.hyperplaneRing σ a)
  let _ := Fintype.ofFinite (Σ a, ↥(primes a))
  have pointwise (i : Σ a, ↥(primes a)) :
      ∃ q : ℕ, ∃ u : ∀ b, L.hyperplaneRing σ b, L.TwistCompatible σ q u ∧ u i.1 ∉ i.2.val :=
    hgen i.1 i.2.val i.2.property
  choose q u hu havoid using pointwise
  let N := Finset.univ.sup q + 1
  refine ⟨N, Nat.succ_pos _, ?_⟩
  intro a P hP
  let i : Σ a, ↥(primes a) := ⟨a, P, hP⟩
  have hle : q i ≤ N := (Finset.le_sup (f := q) (Finset.mem_univ i)).trans
    (Nat.le_succ _)
  let x : ↥L.Hyper := ⟨L.H a, hglobal a⟩
  refine ⟨fun b => u i b * L.coordinateResidue σ x b ^ (N - q i), ?_, ?_⟩
  · have h := L.raise_twist σ (hu i) x (N - q i)
    rw [Nat.add_sub_of_le hle] at h
    exact h
  · have hx : L.coordinateResidue σ x a = 1 := L.coordinateResidue_one σ a (hglobal a)
    change u i a * L.coordinateResidue σ x a ^ (N - q i) ∉ P
    rw [hx, one_pow, mul_one]
    exact havoid i

end

end Q473.Height.LineAtlas
