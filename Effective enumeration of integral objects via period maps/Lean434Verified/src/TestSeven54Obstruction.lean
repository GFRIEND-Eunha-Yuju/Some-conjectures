import TestSeven54Frame

/-! # No holomorphic lift to the pure domain at either original branch point
The hypothetical lift is arbitrary, not required to be diagonal, horizontal,
or supplied with a pointwise choice of Siegel representatives. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Twelve.LegendreProduct PolarizedOrbit Seven53
open Q478.Cone.QuotientModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable {n : ℕ} {T : Type} [TopologicalSpace T] [Plots T] {x : T}

private theorem in_image {q : SiegelTarget n} {b : PureDomain n}
    (h : b ∈ siegelOrbit n q) :
    ∃ P : PeriodDomain n, toPure P = b ∧ siegelQuotient (siegelHomeomorph n P) = q := by
  let := pureAction n
  obtain ⟨Z,rfl⟩ := Quotient.exists_rep q
  change b ∈ siegelOrbit n (siegelQuotient Z) at h
  rw [siegelOrbit_apply] at h
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g • ofSiegel Z, toPure_smul .., ?_⟩
  have e : quotient (g • ofSiegel Z) = quotient (ofSiegel Z) :=
    quotient_eq_iff.mpr ⟨g, rfl⟩
  rw [← orbitHomeomorph_quotient, e, orbitHomeomorph_quotient]
  exact congrArg siegelQuotient ((siegelHomeomorph n).apply_symm_apply Z)

/-- Membership in the actual orbit suffices. Off the neighbourhood of
membership, the auxiliary family can take any value. -/
theorem lift_of_pure {f : T → SiegelTarget n} {b : T → PureDomain n}
    (hb : HolAt b x) (he : ∀ᶠ t in 𝓝 x, b t ∈ siegelOrbit n (f t)) : Lift f x := by
  obtain ⟨P₀,_⟩ := in_image he.self_of_nhds
  have h (t : T) : ∃ P : PeriodDomain n, b t ∈ siegelOrbit n (f t) →
      toPure P = b t ∧ siegelQuotient (siegelHomeomorph n P) = f t := by
    by_cases ht : b t ∈ siegelOrbit n (f t)
    · obtain ⟨P,hP⟩ := in_image ht
      exact ⟨P, fun _ ↦ hP⟩
    exact ⟨P₀, fun h' ↦ (ht h').elim⟩
  choose F hF using h
  have hg : HolAt (fun t ↦ toPure (F t)) x := hb.congr (he.mono fun t ht ↦ (hF t ht).1.symm)
  exact ⟨siegelHomeomorph n ∘ F, matrix_hol hg, he.mono fun t ht ↦ (hF t ht).2.symm⟩

/-- The actual pure orbits used above have no local holomorphic section at
s = 1/4 on the original complex atlas in either example. -/
theorem pure_obstructions :
    (¬ ∃ b : surfaceJ.obj.ratPt → PureDomain 2,
      HolAt b (surfaceToAtlas (sx PeriodJoint.quarterUnit)) ∧
      ∀ᶠ t in 𝓝 (surfaceToAtlas (sx PeriodJoint.quarterUnit)), b t ∈ surfacePure t) ∧
    (¬ ∃ b : coneJ.obj.ratPt → PureDomain 3,
      HolAt b (coneToAtlas (cx PeriodJoint.quarterUnit)) ∧
      ∀ᶠ t in 𝓝 (coneToAtlas (cx PeriodJoint.quarterUnit)), b t ∈ conePure t) := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact atlas_period_maps.1.obstructed (lift_of_pure hb he)
  · rintro ⟨b,hb,he⟩
    exact atlas_period_maps.2.obstructed (lift_of_pure hb he)

end Q478.TheoremSeven.Seven54
end
