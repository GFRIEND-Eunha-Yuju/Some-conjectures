import Q474.Counter.ContactCount
import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization

/-! Test at a projective representative chosen by the orbit construction.
An identity expressing a power as a combination of the equations gives a
reduction test without any smoothness assumption on the special fibre. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.EffectiveVojta.HomogContact
open scoped NumberField Classical

namespace Q474.Counter

private theorem rep_of_coordinates {ι : Type} {K : Type} [Field K]
    (x : (PSpace ι).pt K) (u : ι → K) (h : PSpace.HasCoordinates x u) :
    PSpace.Rep x u := by
  have heq : @PSpace.coordinateRatio ι = fun i j => ⟨PSpace.chart i, PSpace.ratio i j⟩ := by
    funext i j
    exact (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm
  unfold PSpace.HasCoordinates at h
  rw [heq] at h
  refine ⟨h.1, ?_⟩
  intro T _ _ f i hi j
  rw [PSpace.normVec, dite_eq_left hi]
  exact h.2 f i j hi

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp k} {D : Set X}

theorem equation_of_contact {c : Homogeneous π D} {x : X.pt K} {v : FinPlace K}
    (hit : c.hit x v)
    {u : Fin c.embedding.n → K} (hu : c.embedding.Rep x u)
    (hprim : Primitive (v.valuation K) u)
    {p : MvPolynomial (Fin c.embedding.n) k} (hp : p ∈ c.equations)
    (hint : ∀ i, v.valuation K ((π.pt x).toRingHom (p.coeff i)) ≤ 1) :
    v.valuation K (p.eval₂ (π.pt x).toRingHom u) < 1 := by
  by_cases hzero : p = 0
  · simp [hzero]
  obtain ⟨-, w, hw, hwprim, h⟩ := hit
  obtain ⟨a, ha, hlt⟩ := h p hp hzero
  obtain ⟨j, hj⟩ := ha.2
  change v.valuation K (a * (π.pt x).toRingHom (p.coeff j)) = 1 at hj
  rw [map_mul] at hj hlt
  have ha' : 1 ≤ v.valuation K a :=
    hj.symm.le.trans (mul_le_of_le_one_right zero_le (hint j))
  have hw' : c.embedding.Rep x w :=
    rep_of_coordinates (c.embedding.j.pt x) (w ∘ c.embedding.index.symm) hw
  obtain ⟨d, hd⟩ := c.cuts.1 p hp
  rw [primitive_eval_val_eq hu hw' hprim hwprim hd]
  exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le ha') hlt

/-- A local ideal membership identity. Coefficients of the tested equations
and coefficients in the linear combination need only be integral. -/
def ReductionIdentity (c : Homogeneous π D) (x : X.pt K)
    (v : FinPlace K) (z : K) : Prop :=
  ∃ u : Fin c.embedding.n → K, c.embedding.Rep x u ∧ Primitive (v.valuation K) u ∧
    ∃ (d : ℕ) (a : K) (s : Finset (MvPolynomial (Fin c.embedding.n) k))
      (b : MvPolynomial (Fin c.embedding.n) k → K),
      v.valuation K a = 1 ∧ (∀ p ∈ s, p ∈ c.equations) ∧
      (∀ p ∈ s, ∀ i, v.valuation K ((π.pt x).toRingHom (p.coeff i)) ≤ 1) ∧
      (∀ p ∈ s, v.valuation K (b p) ≤ 1) ∧
      a * z ^ d = ∑ p ∈ s, b p * p.eval₂ (π.pt x).toRingHom u

theorem reduction_of_identity {c : Homogeneous π D} {x : X.pt K} {v : FinPlace K} {z : K}
    (h : ReductionIdentity c x v z) (hit : c.hit x v) : v.valuation K z < 1 := by
  obtain ⟨u, hu, hprim, d, a, s, b, ha, hs, hint, hb, hid⟩ := h
  have hlt : v.valuation K (a * z ^ d) < 1 := by
    rw [hid]
    apply (v.valuation K).map_sum_lt one_ne_zero
    intro p hp
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hb p hp))
      (equation_of_contact hit hu hprim (hs p hp) (hint p hp))
  rw [map_mul, ha, one_mul, map_pow] at hlt
  exact lt_of_not_ge fun hge => hlt.not_ge (one_le_pow₀ hge)

end Q474.Counter
