import TestSeven54Obstruction

/-! # Intrinsic lifting locus of each pure period on the original atlas
Pull the pure flags back from an open chart of the symmetric linear model.
Analyticity of matrix coordinates on a singular space is never replaced by an
ambient extension assumption on that space. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Twelve.LegendreProduct PolarizedOrbit Seven53
open Q478.Cone.QuotientModel Q478.Res.Glue.WeightOneChart
open private rank_eq from TestSeven54Analytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable {n : ℕ} {T : Type} [TopologicalSpace T] [Plots T] {x : T}

/-- The inverse flag chart extends locally to the full coordinate space by a
linear projection onto symmetric matrices. This only extends the target chart. -/
theorem hol_of_matrix {F : T → PeriodDomain n}
    (hf : ∀ i j, HolAt (fun t ↦ matrix (F t) i j) x) : HolAt (fun t ↦ toPure (F t)) x := by
  let : Nonempty (PeriodDomain n) := ⟨F x⟩
  obtain ⟨p, hp⟩ := (symmetric n).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let r := p.toContinuousLinearMap
  have pr (P : PeriodDomain n) : r (matrix P) = coord P := LinearMap.congr_fun hp (coord P)
  let G : Coordinates n → PeriodDomain n := Function.invFun coord ∘ r
  have ret (P : PeriodDomain n) : G (matrix P) = P := by
    rw [show G (matrix P) = Function.invFun coord (r (matrix P)) from rfl, pr]
    exact Function.leftInverse_invFun (open_coord n).injective P
  have ev : r =ᶠ[𝓝 (matrix (F x))] coord ∘ G := by
    have h : r (matrix (F x)) ∈ Set.range coord := ⟨_, (pr _).symm⟩
    filter_upwards [r.continuous.continuousAt.eventually ((open_coord n).isOpen_range.eventually_mem h)] with z hz
    exact (Function.invFun_eq hz).symm
  have hg : HolAt (fun z ↦ toPure (G z)) (matrix (F x)) := by
    apply regAt_subtype.mpr
    apply Positive.flag_horizontal_hol (F := fun z ↦ (toPure (G z)).val)
    filter_upwards [ev.eventuallyEq_nhds] with y hy
    have hs : SectionsAt G y := sections_coord.mpr ((r.analyticAt y).congr hy)
    refine ⟨fun a ↦ Eventually.of_forall fun z ↦ (rank_eq (G z) (G y) a).le, ?_⟩
    intro a v hv
    obtain ⟨s,ha,hm,he⟩ := hs a v hv
    exact ⟨s, ⟨ha,hm⟩, he, fun u ↦ PolarizedOrbit.horizontal G y u a s ha hm⟩
  have hm : HolAt (matrix ∘ F) x := regAt_pi.mpr (fun i ↦ regAt_pi.mpr (hf i))
  exact (hg.comp (f := matrix ∘ F) hm).congr
    (Eventually.of_forall fun t ↦ congrArg toPure (ret (F t)))

/-- Equivalence on any analytic source, at the original point. -/
theorem lift_iff_pure (f : T → SiegelTarget n) (x : T) :
    Lift f x ↔ ∃ b : T → PureDomain n, HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ siegelOrbit n (f t) := by
  constructor
  · rintro ⟨Z,hZ,he⟩
    refine ⟨fun t ↦ toPure (ofSiegel (Z t)), hol_of_matrix (F := ofSiegel ∘ Z) ?_, ?_⟩
    · intro i j
      simpa only [Function.comp_apply, matrix_ofSiegel] using hZ i j
    filter_upwards [he] with t ht
    rw [ht, siegelOrbit_apply]
    let := pureAction n
    exact MulAction.mem_orbit_self _
  · rintro ⟨b,hb,he⟩
    exact lift_of_pure hb he

theorem pure_loci :
    (∀ x : surfaceJ.obj.ratPt, (∃ b : surfaceJ.obj.ratPt → PureDomain 2,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ surfacePure t) ↔ x ≠ surfaceToAtlas (sx PeriodJoint.quarterUnit)) ∧
    (∀ x : coneJ.obj.ratPt, (∃ b : coneJ.obj.ratPt → PureDomain 3,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ conePure t) ↔ x ≠ coneToAtlas (cx PeriodJoint.quarterUnit)) :=
  ⟨fun x ↦ (lift_iff_pure surfaceMap x).symm.trans (atlas_period_maps.1.locus x),
   fun x ↦ (lift_iff_pure coneMap x).symm.trans (atlas_period_maps.2.locus x)⟩

end Q478.TheoremSeven.Seven54
end
