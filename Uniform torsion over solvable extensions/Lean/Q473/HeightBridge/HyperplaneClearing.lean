import Q473.HeightBridge.HyperplanePowers

/-! # Constructing the local generators of the twist by clearing denominators -/

namespace Q473.Height.LineAtlas

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k F A : Type} [Field k] [Field F] [Algebra k F]
    (L : LineAtlas k F A) (σ : ↥L.Hyper)

/-- A compatible family before restriction still satisfies the transition
law on the Cartier divisor, without reducing the divisor. -/
theorem twist_of_chart_family (q : ℕ) (v : ∀ a, ↥(L.chart a))
    (h : ∀ a b, (v b).val * (L.J a / L.J b) =
      (v a).val * (L.H a / L.H b) ^ q) :
    L.TwistCompatible σ q
      (fun a => Ideal.Quotient.mk (Ideal.span {L.equation σ a}) (v a)) := by
  intro a b
  have he : Subalgebra.inclusion (L.right a b) (v b) * L.canonicalTransition a b =
      Subalgebra.inclusion (L.left a b) (v a) * L.hyperTransition a b ^ q := by
    apply Subtype.ext
    exact h a b
  have hr := congrArg (Ideal.Quotient.mk (L.overlapIdeal σ a b)) he
  rw [map_mul, map_mul, map_pow] at hr
  exact hr

private theorem unit_avoids_prime {R : Type} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) {x : R} (hx : IsUnit x) : x ∉ P := by
  obtain ⟨u, rfl⟩ := hx
  intro hu
  apply hP.ne_top
  apply P.eq_top_iff_one.mpr
  simpa only [Units.inv_mul] using P.mul_mem_left (↑(u⁻¹) : R) hu

/-- A fixed chart admits a twist generator which is a unit on that chart.
The exponent is the maximum of the finitely many denominator exponents. -/
theorem twist_generator_of_clearing [Finite A] (a : A) (d : ℕ) (r : A → F)
    (hr : ∀ b, r b ∈ L.chart b)
    (unit : ∃ w : (L.chart a)ˣ, ((w : L.chart a) : F) = r a)
    (transition : ∀ b c, r c = r b * (L.H b / L.H c) ^ d)
    (clearDen : ∀ b, ∃ m : ℕ, (L.J b / L.J a) * r b ^ m ∈ L.chart b) :
    ∃ q : ℕ, ∃ u : ∀ b, L.hyperplaneRing σ b, L.TwistCompatible σ q u ∧ IsUnit (u a) := by
  classical
  let _ := Fintype.ofFinite A
  choose exponent hexponent using clearDen
  let m := Finset.univ.sup exponent
  have reg (b : A) : L.J b / L.J a * r b ^ m ∈ L.chart b := by
    have hle : exponent b ≤ m := Finset.le_sup (f := exponent) (Finset.mem_univ b)
    have hm := (L.chart b).mul_mem (hexponent b)
      ((L.chart b).pow_mem (hr b) (m - exponent b))
    rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hle] at hm
  let v : ∀ b, ↥(L.chart b) := fun b => ⟨_, reg b⟩
  refine ⟨d * m, fun b => Ideal.Quotient.mk (Ideal.span {L.equation σ b}) (v b),
    L.twist_of_chart_family σ (d * m) v ?_, ?_⟩
  · intro b c
    have hj : L.J c / L.J a * (L.J b / L.J c) = L.J b / L.J a := by
      rw [mul_comm, ← mul_div_assoc, div_mul_cancel₀ _ (L.J_ne c)]
    change L.J c / L.J a * r c ^ m * (L.J b / L.J c) =
      L.J b / L.J a * r b ^ m * (L.H b / L.H c) ^ (d * m)
    calc
      _ = L.J c / L.J a * (L.J b / L.J c) * r c ^ m := by ac_rfl
      _ = _ := by rw [hj, transition b c, mul_pow, pow_mul, mul_assoc]
  · obtain ⟨w, hw⟩ := unit
    have he : v a = (w : L.chart a) ^ m := by
      apply Subtype.ext
      change L.J a / L.J a * r a ^ m = ((w : L.chart a) : F) ^ m
      rw [div_self (L.J_ne a), one_mul, hw]
    have hu : IsUnit (v a) := by rw [he]; exact w.isUnit.pow m
    exact hu.map (Ideal.Quotient.mk (Ideal.span {L.equation σ a}))

theorem pointwise_of_clearing [Finite A]
    (clearDen : ∀ a, ∃ (d : ℕ) (r : A → F), (∀ b, r b ∈ L.chart b) ∧
      (∃ u : (L.chart a)ˣ, ((u : L.chart a) : F) = r a) ∧
      (∀ b c, r c = r b * (L.H b / L.H c) ^ d) ∧
      ∀ b, ∃ m : ℕ, (L.J b / L.J a) * r b ^ m ∈ L.chart b) :
    L.PointwiseGeneration σ := by
  intro a P hP
  obtain ⟨d, r, hr, hw, htrans, hm⟩ := clearDen a
  obtain ⟨q, u, hu, hunit⟩ := L.twist_generator_of_clearing σ a d r hr hw htrans hm
  exact ⟨q, u, hu, unit_avoids_prime hP.1 hunit⟩

end

end Q473.Height.LineAtlas
