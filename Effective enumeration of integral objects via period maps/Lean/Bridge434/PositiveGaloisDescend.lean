import PositiveGaloisOrbit
import PositiveGaloisCoeff
import PositiveGaloisLift

open OAI.NumberTheory.Transcendence.Effective Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith MvPolynomial
namespace Positive
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false
variable (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}

private theorem list_preimage {α β : Type} (F : α → β) (l : List β)
    (h : ∀ y ∈ l, ∃ x, F x = y) : ∃ t : List α, t.map F = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y l ih =>
    obtain ⟨x, rfl⟩ := h y (by simp)
    obtain ⟨t, ht⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨x :: t, by rw [List.map_cons, ht]⟩

def invariantEqns (f : Eqns k) : Eqns k :=
  f.flatMap fun p => coeffList (orbitProd (conjugates K p))

theorem invariantEqns_points (f : Eqns k) (hf : GaloisStable K f) :
    points (invariantEqns K f) = points f := by
  ext x
  constructor
  · intro hx p hp
    apply (orbitProd_zero_iff (conjugates K p) x).mp _ p (self_mem_conjugates K p)
    exact (coeffList_zero_iff _ x).mpr fun r hr =>
      hx r (List.mem_flatMap.mpr ⟨p, hp, hr⟩)
  · intro hx r hr
    obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    apply (coeffList_zero_iff (orbitProd (conjugates K p)) x).mp _ r hr
    apply (orbitProd_zero_iff _ x).mpr
    intro u hu
    obtain ⟨σ, rfl⟩ := (mem_conjugates K p u).mp hu
    have h := (mem_galoisCut σ⁻¹ f x).mpr ⟨hx, hf σ⁻¹ x hx⟩
    exact h (MvPolynomial.map (σ⁻¹).val.symm.toRingHom p)
      (List.mem_append_right _ (List.mem_map_of_mem hp))

theorem galois_equations (f : Eqns k) (hf : GaloisStable K f) :
    ∃ g : List (MvPolynomial (Fin k) K),
      points (g.map (MvPolynomial.map (inclQbar K).toRingHom)) = points f := by
  have h (r) (hr : r ∈ invariantEqns K f) :
      ∃ q : MvPolynomial (Fin k) K, MvPolynomial.map (inclQbar K).toRingHom q = r := by
    obtain ⟨p, _, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hr
    apply fixed_poly_lift K
    intro σ
    have he := congrArg (fun Q : Polynomial (MvPolynomial (Fin k) qbar) =>
      Q.coeff n) (orbitProd_fixed K p σ)
    try dsimp only at he
    rw [Polynomial.coeff_map] at he
    exact he
  obtain ⟨g, hg⟩ := list_preimage (MvPolynomial.map (inclQbar K).toRingHom)
    (invariantEqns K f) h
  exact ⟨g, by rw [hg, invariantEqns_points K f hf]⟩

#print axioms invariantEqns_points
#print axioms galois_equations
end
end Positive
