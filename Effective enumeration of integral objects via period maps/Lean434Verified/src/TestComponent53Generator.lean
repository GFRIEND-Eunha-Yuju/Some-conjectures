import TestComponent53Consumer
import TestSplit53Ideal

/-! # Principality on a normal, possibly singular, equivariant refinement

The ordinary blowup and the equivariant stage may be unrelated. Only closed
points above the bad locus of the original node need to be tested. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace Topology
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
variable {X Z M S : Scheme.{0}}
open AtlasAction AtlasAction.ArithmeticStage

theorem normal_cartier_iff_closed_generators {k : Type} [Field k] (f : X ⟶ Sp k) [LocallyOfFiniteType f] (hn : nnNormal X)
    {U : X.Opens} (d : Dense (U : Set X)) {I : X.IdealSheafData} (c : (I.comap U.ι).IsCartier) :
    I.IsCartier ↔ ∀ x ∈ closedPoints X, x ∉ U → ∃ a : X.Os x, I.stalk x = Ideal.span {a} := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have good (x : X) (hx : x ∈ U) : PrincipalCartier (I.stalk x) := by
    let y : U.toScheme := ⟨x,hx⟩
    have hy := c.principal y
    rw [stalk_comap] at hy
    exact PrincipalCartier.of_map _ (U.ι.bijective_mapOs y) hy
  constructor
  · intro h x _ _
    obtain ⟨a,_,e⟩ := h.principal x
    exact ⟨a,e⟩
  intro h
  refine ⟨fg I,fun x ↦ ?_⟩
  have nz : I.stalk x ≠ ⊥ := by
    intro he
    have eq := ((fg I).fgAt x).eventually_eq (fg_bot.fgAt x) (he.trans (stalk_bot x).symm)
    obtain ⟨G,hG,op,hx⟩ := mem_nhds_iff.mp eq
    obtain ⟨y,hy,gy⟩ := d.exists_mem_open op ⟨x,hx⟩
    have y0 : I.stalk y = ⊥ := (show I.stalk y = (⊥ : X.IdealSheafData).stalk y from hG gy).trans (stalk_bot y)
    obtain ⟨a,ha,ea⟩ := good y hy
    have : IsDomain (X.Os y) := (hn y).1
    exact mem_nonZeroDivisors_iff_ne_zero.mp ha (Ideal.span_singleton_eq_bot.mp (ea.symm.trans y0))
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨a,ha⟩ : ∃ a : X.Os y, I.stalk y = Ideal.span {a} := by
    by_cases hU : y ∈ U
    · obtain ⟨b,_,e⟩ := good y hU
      exact ⟨b,e⟩
    · exact h y hc hU
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  have eq := ((fg I).fgAt y).eventually_eq (fgAt_span_singleton hs) ha
  obtain ⟨G,hG,op,gy⟩ := mem_nhds_iff.mp eq
  have hx : I.stalk x = Ideal.span {s x} := hG ((specializes_iff_mem_closure.mpr hy).mem_open op gy)
  have : IsDomain (X.Os x) := (hn x).1
  exact ⟨s x,mem_nonZeroDivisors_iff_ne_zero.mpr (fun e ↦ nz (hx.trans (Ideal.span_singleton_eq_bot.mpr e))),hx⟩

variable {D : Atlas S} {K : IntermediateField ℚ ℂ} {a : Z ⟶ D.U} {z : Z ⟶ Sp K}
  [LocallyOfFiniteType z] {A : AtlasAction D a z}

/-- The test is on `L.X`, not on the (usually different) smooth blowup. -/
theorem cartier_on_normal_stage (L : ArithmeticStage A) (hn : nnNormal L.X)
    {I : Z.IdealSheafData} (c : (I.comap z.smoothLocus.ι).IsCartier) :
    (I.comap L.p).IsCartier ↔ ∀ x ∈ closedPoints L.X, L.p x ∉ z.smoothLocus →
      ∃ t, (I.comap L.p).stalk x = Ideal.span {t} := by
  have := IsProjective.isProper L.p
  refine normal_cartier_iff_closed_generators (L.p ≫ z) hn (U := L.p ⁻¹ᵁ z.smoothLocus) L.dense ?_
  rw [← comap_comp,← morphismRestrict_ι,comap_comp]
  exact c.comap _

/-- Coefficients stay in the original field.  No action on `I.blowup` is needed. -/
theorem dominates_on_normal_stage (L : ArithmeticStage A) (hn : nnNormal L.X)
    {I : Z.IdealSheafData} (c : (I.comap z.smoothLocus.ι).IsCartier)
    (hc : ∀ x ∈ closedPoints L.X, L.p x ∉ z.smoothLocus →
      ∃ t, (I.comap L.p).stalk x = Ideal.span {t}) :
    ∃ k : L.X ⟶ I.blowup, k ≫ I.π = L.p := by
  have h := (cartier_on_normal_stage L hn c).mpr hc
  exact ⟨I.isBlowup_π.lift L.p h,I.isBlowup_π.lift_fac ..⟩

#print axioms normal_cartier_iff_closed_generators
#print axioms dominates_on_normal_stage
end Positive.Whole.Split53
end
