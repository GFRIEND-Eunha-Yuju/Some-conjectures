import ZeroTable
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial Q478.External
open scoped Classical
namespace Positive
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
noncomputable section
abbrev Eqns (n : ℕ) := List (MvPolynomial (Fin n) qbar)
def points {n : ℕ} (f : Eqns n) : Set (Fin n → qbar) :=
  {x | ∀ p ∈ f, aeval x p = 0}

theorem finite_iff {n : ℕ} (f : Eqns n) :
    (points f).Finite ↔ ∃ l : List (Fin n → qbar), ∀ i : Fin l.length → Fin n,
      (∏ j, (X (i j) - C (l.get j (i j)))) ∈ (Ideal.span {p | p ∈ f}).radical := by
  simp only [ZeroTable.covers_iff]
  constructor
  · intro h
    exact ⟨h.toFinset.toList,fun x hx => by simpa using (show x ∈ points f from hx)⟩
  · rintro ⟨l,hl⟩
    exact l.finite_toSet.subset fun x hx => hl x hx

@[effect] theorem semi_finite :
    Can (INPUT n : ℕ, INPUT f : Eqns n, semi (points f).Finite) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro n f
  rw [finite_iff]
  eff_have hj : getE (Ideal.span {p | p ∈ f}).radical
  · eff
  eff_obtain g hg := hj
  change Ideal.span {p | p ∈ g} = (Ideal.span {p | p ∈ f}).radical at hg
  rw [← hg]
  eff_apply can_semi_exists
  · eff
  · eff_intro l
    eff

#print axioms semi_finite
end
end Positive
