import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Add a distinguished coordinate to the affine charts witnessing ampleness.
The immersion is only locally closed; properness over the field is not assumed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 600000

variable {X S : Scheme.{0}} [IsAffine S] {L : X.Line}

-- The generator-extension argument of Geo/Proj/AmplePowers, keeping the chart data.
private theorem powers_embed (f : X ⟶ S) [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {s : X.Raw} (hs : L.Reg s) (ha : IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L^n).EmbedsChart f (s^n) := by
  obtain ⟨B, hb⟩ := f.exists_sectionGenerators ha
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (eventually_all_finset B).mpr (fun b _ => hs.eventually_extend_func (X.regOn_rawOf _ b))]
    with n hn hi
  refine ⟨_, X.unitOpen_pow s hn.ne', ha, B, hb, fun b hmem => ?_⟩
  obtain ⟨w, hw, e, -⟩ := hi b hmem
  exact ⟨w, hw, fun x hx => by rw [e x hx, X.rawOf_apply b hx, Pi.pow_apply]⟩

/-- A relative immersion with a prescribed hyperplane complement. -/
theorem ampleUnit_chart (f : X ⟶ S) [LocallyOfFiniteType f]
    {V : Set X} (h : Scheme.AmpleUnit V) :
    ∃ (σ : Type) (_ : Finite σ) (v : X ⟶ PSpace σ) (k : σ),
      IsImmersion (prod.lift f v) ∧ ∀ x, v x ∈ PSpace.chart k ↔ x ∈ V := by
  obtain ⟨A, a, hA, ra, ea⟩ := h
  have := hA.compactSpace
  have := hA.isSeparated
  obtain ⟨d, hd, ι, _, s, hg, ha⟩ := hA.exists_generates
  obtain ⟨n, hn, hi⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr
    (fun i => powers_embed f (hg.reg i) (ha i)))).exists
  choose U e aff B hb ht using hi
  have ht' (i : ι) (b : B i) := ht i b b.property
  choose t hr eq using ht'
  let v : Option (ι ⊕ (Σ i, B i)) → X.Raw
    | none => (a ^ d) ^ n
    | some (.inl i) => s i ^ n
    | some (.inr p) => t p.1 p.2
  have hv : ((A ^ d) ^ n).Generates v := by
    constructor
    · exact fun | none => (ra.pow d).pow n
                | some (.inl i) => (hg.reg i).pow n
                | some (.inr p) => hr p.1 p.2
    · intro x
      obtain ⟨i, hx⟩ := hg.exists_isUnit x
      exact ⟨some (.inl i), hx.pow n⟩
  refine ⟨_, inferInstance, hv.hom, none, ?_, fun x => (hv.hasCoords.mem_chart _ x).trans
    ((isUnit_pow_iff hn.ne').trans ((isUnit_pow_iff hd.ne').trans (ea x)))⟩
  apply IsImmersion.of_forall_exists_mem
  intro x
  obtain ⟨i, hx⟩ := hg.exists_isUnit x
  have := hv.hasCoords.isClosedImmersion_restrict (aff i) (hb i) (some (.inl i)) (e i)
    (fun b hmem => ⟨some (.inr ⟨i, ⟨b, hmem⟩⟩), eq i ⟨b, hmem⟩⟩)
  refine ⟨PSpace.relChart S (some (.inl i)), ?_, inferInstance⟩
  change x ∈ prod.lift f hv.hom ⁻¹ᵁ PSpace.relChart S (some (.inl i))
  rw [PSpace.relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd]
  exact (hv.hasCoords.mem_chart _ x).mpr (hx.pow n)

#print axioms ampleUnit_chart
end Q478.Power60
