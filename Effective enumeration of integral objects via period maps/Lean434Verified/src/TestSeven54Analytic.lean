import TestSeven54Orbit

/-! # Horizontal Siegel germs imply the full pure-domain lifting condition
This conversion works pointwise in the actual smooth analytic charts. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open AlgebraicGeometry CategoryTheory Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading
open PolarizedOrbit (PeriodDomain SiegelTarget Siegel ofSiegel integralSp grading grading_step)
open Positive.TheoremSix Positive.PathGeneration Positive.Whole.Seven44
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 6500
variable {n m : ℕ}

private theorem rank_eq (F G : PeriodDomain n) (p : ℤ) :
    finrank ℂ (F.val p) = finrank ℂ (G.val p) := by
  by_cases h : p ≤ 0
  · rw [F.property.exhaustive p h, G.property.exhaustive p h]
  by_cases k : p = 1
  · subst p; rw [F.property.rank, G.property.rank]
  rw [F.property.separated p (by omega), G.property.separated p (by omega)]

private theorem flag_horizontal {F : Cn m → PeriodDomain n} {z : Cn m}
    (hs : HasSectionsAt (fun w ↦ (F w).val) z)
    (hh : HorizontalAt (fun w ↦ (F w).val) z) :
    VHS.Horizontal (fun w ↦ (toPure (F w)).val.fil) z := by
  refine ⟨fun p ↦ Eventually.of_forall fun y ↦ (rank_eq (F y) (F z) p).le, ?_⟩
  intro p v hv
  obtain ⟨s, ha, hm, he⟩ := hs p v hv
  exact ⟨s, ⟨ha, hm⟩, he, fun u ↦ hh u p s ha hm⟩

/-- The filtration of the chosen pure-domain lift is literally the filtration
in the horizontal-plot test.  Its sections plus constant ranks give holomorphy. -/
theorem hol_horizontal {Z : Cn m → Siegel n} {z : Cn m}
    (hz : ∀ᶠ x in 𝓝 z, HasSectionsAt (fun w ↦ (grading (ofSiegel (Z w))).step) x ∧
      HorizontalAt (fun w ↦ (grading (ofSiegel (Z w))).step) x) :
    HolAt (fun w ↦ toPure (ofSiegel (Z w))) z ∧
      HorizontalAt (fun w ↦ (toPure (ofSiegel (Z w))).val.fil) z := by
  have e : (fun w ↦ (grading (ofSiegel (Z w))).step) = (fun w ↦ (ofSiegel (Z w)).val) :=
    funext fun _ ↦ funext (grading_step _)
  rw [e] at hz
  refine ⟨regAt_subtype.mpr ?_, hz.self_of_nhds.2⟩
  apply Positive.flag_horizontal_hol (F := fun w ↦ (toPure (ofSiegel (Z w))).val)
  exact hz.mono fun _ h ↦ flag_horizontal (F := ofSiegel ∘ Z) h.1 h.2

/-- No new smoothness or chart hypothesis on the original base. -/
theorem after_resolution {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [Smooth ρ] {s : (Sp ℂ).pt ℂ}
    {f : ρ.An s → SiegelTarget n} (hf : ∀ y, Horizontal f y) :
    Pure.AfterResolution (weightOne n) (complexify n) (integralSp n) (integral_isometric n)
      (siegelOrbit n ∘ f) := by
  let := (weightOne n).domainAction (complexify n) (integralSp n) (integral_isometric n)
  intro y
  obtain ⟨c, hy⟩ := (ρ.smoothAt y.val.support).hasDim_an (x := y)
  obtain ⟨Z, _, _, hp⟩ := hf y
  have hg := hp c.symm (c y) (c.left_inv hy) (c.symm_regAt (c.map_source hy))
  refine ⟨_, c, hy, fun w ↦ toPure (ofSiegel (Z (c.symm w))), ?_⟩
  filter_upwards [hg.eventually_nhds] with z hz
  have h := hol_horizontal (Z := Z ∘ c.symm) (z := z) (hz.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  refine ⟨h.1, h.2, ?_⟩
  rw [Function.comp_apply, hz.self_of_nhds.2.2, siegelOrbit_apply]

/-- On any of the original presentations the actual constructor consumes just
the scheme resolution and the corresponding horizontal Siegel map. -/
theorem seven_of_siegel {R : Bridge434.Cech.Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {U : Scheme.{0}} {i : U ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    {f : J.obj.ratPt → SiegelTarget n} (hf : ∀ c, (f ⁻¹' {c}).Finite)
    (ha : ∀ u, f (J.source u) = f (J.target u))
    (hh : ∀ y, Horizontal ((f ∘ J.objPoints) ∘ r.an hr.over) y) : SevenPeriod J := by
  exact SevenPeriod.resolved (H := weightOne n) (β := complexify n) (Γ := integralSp n)
    (hΓ := integral_isometric n) (period := siegelOrbit n ∘ f) hr hi (fibres hf)
    (fun u ↦ congrArg (siegelOrbit n) (ha u)) (after_resolution hh)

end Q478.TheoremSeven.Seven54
end
