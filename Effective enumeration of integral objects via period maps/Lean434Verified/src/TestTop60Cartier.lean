import TestTop60Pole
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! Actual multiplication by the section of an effective boundary divisor.
The line and section for an arbitrary multiplicity vector are constructed,
not given. A single choice works for every power and every degree. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false
set_option maxHeartbeats 140000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}

/-- The ideal of ∑ᵢ νᵢ Dᵢ on the compactification, not its reduction. -/
abbrev poles (t : Finset B.Label) (ν : B.Label → ℕ) := ∏ i ∈ t, (B.D i) ^ ν i

lemma poles_cartier (t : Finset B.Label) (ν : B.Label → ℕ) :
    (poles B t ν).IsCartier :=
  isCartier_prod fun i _ => (B.snc.isCartier i).pow (ν i)

lemma poles_off (t : Finset B.Label) (ν : B.Label → ℕ) (x : B.bar.X)
    (hx : ∀ i, x ∉ (B.D i).support) : (poles B t ν).stalk x = ⊤ := by
  have h (i : B.Label) : (B.D i).stalk x = ⊤ := by
    by_contra hn
    exact hx i ((mem_support_iff_stalk_ne_top ..).mpr hn)
  rw [poles, stalk_prod]
  simp only [stalk_pow, h, Ideal.one_eq_top.symm, one_pow, Finset.prod_const_one]

variable [HodgeComparison] (s : K →+* ℂ)
include s

/-- Every positive or zero power of any section invertible off the boundary
acts injectively on the cohomology of the *fixed*, untwisted top log sheaf. -/
theorem section_injective (hd : ∀ x, B.bar.π.rdim x ≤ d)
    {L : B.bar.X.Line} {a : B.bar.X.Raw} (ha : L.Reg a)
    (hu : ∀ x, (∀ i, x ∉ (B.D i).support) → IsUnit (a x)) (n : ℕ) (q : ℤ) :
    Injective (((logForms B d).smulMap (a ^ n) (ha.pow n)).H q) := by
  apply pole_injective B s hd
  intro x hx
  exact ((hu x hx).pow n).smul_bijective

/-- No line bundle, equation, support, or cohomological hypothesis on the
additional poles. The section cuts out the prescribed scheme-theoretic ideal. -/
theorem boundary_powers (hd : ∀ x, B.bar.π.rdim x ≤ d)
    (t : Finset B.Label) (ν : B.Label → ℕ) :
    ∃ (L : B.bar.X.Line) (a : B.bar.X.Raw) (ha : L.Reg a),
      (∀ x, (poles B t ν).stalk x = Ideal.span {a x}) ∧
      ∀ (n : ℕ) (q : ℤ), Injective (((logForms B d).smulMap (a ^ n) (ha.pow n)).H q) := by
  obtain ⟨L,a,ha,eq⟩ := (poles_cartier B t ν).exists_line
  refine ⟨L,a,ha,eq,section_injective B s hd ha ?_⟩
  intro x hx
  exact Ideal.span_singleton_eq_top.mp ((eq x).symm.trans (poles_off B t ν x hx))

end Q478.Top60
