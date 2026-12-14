import Q474.Geometry.TimeAlgebraic
import Q474.Geometry.TorusOrbit
import Q474.Geometry.TorusGraphTests

/-! A certificate for the pure-time branch consists of a polynomial over
the integers. Its constant term gives the bound, with no root isolation. -/

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra Polynomial
open OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry

noncomputable section
variable {K α κ : Type} [Field K] [Fintype α] [Fintype κ]

def timeTest (s : List (MvPolynomial (Bool × Option α) K))
    (d : MvPolynomial (Bool × Option α) K) (b : ℕ) : Prop :=
  d = 1 ∧ 1 ∉ torusNodeIdeal s ∧
    ∃ p : ℤ[X], p.coeff 0 ≠ 0 ∧ (p.coeff 0).natAbs = b ∧
      aeval (MvPolynomial.X (true, (none : Option α))) p ∈ torusNodeIdeal s

theorem semi_timeTest :
    Can (ALL (α K : Type) [Fintype α] [Field K] [CharZero K] [ERep α] [ERep K],
      enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × Option α) K))
        (d : MvPolynomial (Bool × Option α) K) (b : ℕ), semi (timeTest s d b)) := by
  eff_intro' α K s d b
  eff_have data : finData (Option α)
  · eff
  eff_obtain l hl := data eff_snd
  eff_have : INPUT r, getE (r ∈ torusNodeIdeal s)
  · eff_intro r
    rw [torusNodeIdeal, Ideal.mem_comap]
    eff_apply effective_torus_node_mem (Option α) K s l r hl <;> eff
  unfold timeTest
  eff_apply can_semi_and
  · eff_apply can_semi_of_decide
    eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply can_semi_of_decide
    eff
  eff_intro _
  eff_apply can_semi_exists
  · eff
  eff_intro p
  eff_apply can_semi_of_decide
  eff

theorem timeTest.sound [CharZero K] (g : α → K) (hg : ∀ i, g i ≠ 0)
    {s : List (MvPolynomial (Bool × Option α) K)}
    {d : MvPolynomial (Bool × Option α) K} {b : ℕ} (h : timeTest s d b) :
    let z := fun m => torusEvaluation (orbitTuple g hg m)
    torusPresentation K (Option α) d ∉ nodeRadical (torusPresentation K (Option α)) s ∧
      ∀ m, nodeHit (torusPresentation K (Option α)) z s m →
        z m (torusPresentation K (Option α) d) ≠ 0 → m ≤ b := by
  intro z
  obtain ⟨rfl, h1, p, hp, rfl, he⟩ := h
  refine ⟨h1, ?_⟩
  intro m hm _
  by_cases hpos : 0 < m
  · let η := (z m).comp (torusPresentation K (Option α))
    let t : MvPolynomial (Bool × Option α) K := MvPolynomial.X (true, none)
    have ht : η.toIntAlgHom t = algebraMap ℤ K (m : ℤ) := by
      change torusEvaluation (orbitTuple g hg m)
        (torusPresentation K (Option α) (MvPolynomial.X (true, none))) = _
      rw [torusPresentation_pos, torusEvaluation_basis]
      simp [orbitTuple, hpos]
    have hz : η.toIntAlgHom (aeval t p) = 0 := hm.radical (Ideal.mem_comap.mp he)
    rw [← aeval_algHom_apply, ht, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    exact time_coefficient_bound p hp m
      ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ K)).mp hz)
  · omega

theorem timeTest.complete [NumberField K] {W : Scheme.{0}} [IsIntegral W]
    (i : W ⟶ Sp (AddMonoidAlgebra K (Option α → ℤ))) [IsClosedImmersion i]
    (s : List (MvPolynomial (Bool × Option α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K (Option α)) s)
    (hp : Set.range i ≠ Set.univ) :
    letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))).spFn.toAlgebra
    ∀ e : minimalDifferenceLattice (genericEquations K
        (fun j => W.atGen (stratumUnits i j).val)) ≃ₗ[ℤ] (κ → ℤ),
      (∀ j l, (e.symm (Pi.basisFun ℤ κ j)).val (some l) = 0) →
      ∃ d b, timeTest s d b := by
  letI := (i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))).spFn.toAlgebra
  intro e ht
  obtain ⟨p, hp, he⟩ := pure_time_integer_relation
    (fun j => W.atGen (stratumUnits i j).val)
    (fun j => ((stratumUnits i j).isUnit.map W.atGen).ne_zero) (stratum_relation i hp) e ht
  let η := i.spFn.comp (torusPresentation K (Option α))
  have hk : torusNodeIdeal s = RingHom.ker η := by
    rw [torusNodeIdeal, ← hi]
    rfl
  refine ⟨1, _, rfl, ?_, p, hp, rfl, ?_⟩
  · rw [hk, RingHom.mem_ker, map_one]
    exact one_ne_zero
  · rw [hk, RingHom.mem_ker]
    change η.toIntAlgHom (aeval (MvPolynomial.X (true, none)) p) = 0
    rw [← aeval_algHom_apply, RingHom.toIntAlgHom_apply]
    dsimp only [η]
    rw [RingHom.comp_apply, torusPresentation_pos]
    exact he

end
end Q474.Geometry

