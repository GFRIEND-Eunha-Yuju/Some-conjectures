import CurveModification
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
import OAI.NumberTheory.Vojta.Noetherian

/-!
# Enlarging a boundary off a prescribed point of a rank open

Use a section of a positive power of an ample line to find an affine open
inside the good locus. Its complement is taken with its **reduced** ideal:
regular local rings are factorial, so taking the radical preserves the
Cartier property. In dimension at most one the original complement itself
works. No normal crossings claim is made for the new divisor.
-/

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData

namespace Positive.Active.Deng.ExceptionalDivisor

variable {k : Type} [Field k] {Y : SchFT k} [Smooth Y.π]
  {D U : Set Y.X}

/-- A locally principal ideal which is the unit ideal on a dense open has
nonzero generators at every stalk. This also works on a disconnected base. -/
theorem isCartier_of_dense {I : Y.X.IdealSheafData} (hd : Dense (I.support : Set Y.X)ᶜ)
    (hp : ∀ y, ∃ a, I.stalk y = Ideal.span {a}) : I.IsCartier := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  refine ⟨I.fg, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := hp y
  have := Y.π.isDomain_os y
  refine ⟨a, mem_nonZeroDivisors_of_ne_zero ?_, ha⟩
  intro hzero
  have eq : I.stalk y = (⊥ : Y.X.IdealSheafData).stalk y := by
    rw [stalk_bot, ha, Ideal.span_singleton_eq_bot]
    exact hzero
  obtain ⟨z, hz, he⟩ := ((mem_closure_iff_frequently.mp (hd y)).and_eventually
    (I.fg.eventually_stalk_eq (⊥ : Y.X.IdealSheafData).fg eq)).exists
  have := Y.π.isDomain_os z
  apply hz
  change z ∈ I.support
  rw [mem_support_iff_stalk_ne_top, he, stalk_bot]
  exact bot_ne_top

/-- The reduced support of an effective Cartier divisor on a smooth scheme
is Cartier. Locally, `a ∣ b ^ n` for some `n` iff the squarefree part of
`a` divides `b`. The generator `a` is nonzero even away from the support. -/
theorem radical_isCartier {I : Y.X.IdealSheafData} (hI : I.IsCartier) :
    I.radical.IsCartier := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  refine hI.of_support_le (support_radical I).le fun y ↦ ?_
  obtain ⟨a, ha, he⟩ := hI.exists_stalk y
  have := Y.π.isRegularLocalRing y
  have := Y.π.isDomain_os y
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.X.Os y)
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Y.X.Os y)
  refine ⟨UniqueFactorizationMonoid.radical a, ?_⟩
  rw [stalk_radical, he]
  ext b
  simp only [Ideal.mem_radical_iff, Ideal.mem_span_singleton]
  exact UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd (nonZeroDivisors.ne_zero ha)

/-- The ideal used by the logarithmic boundary API, not merely a (possibly
nonreduced) ideal with the same zero set. -/
theorem boundaryIdeal_support_isCartier {I : Y.X.IdealSheafData} (hI : I.IsCartier) :
    (boundaryIdeal (I.support : Set Y.X)).IsCartier := by
  rw [boundaryIdeal_of_isClosed I.support.isClosed]
  change (vanishingIdeal I.support).IsCartier
  rw [vanishingIdeal_support]
  exact radical_isCartier (Y := Y) hI

/-- A dense unit open of a global section has reduced Cartier complement. -/
theorem unitOpen_compl_isCartier {L : Y.X.Line} {s : Y.X.Raw} (hs : L.Reg s)
    (hd : Dense (Y.X.unitOpen s : Set Y.X)) :
    (boundaryIdeal (Y.X.unitOpen s : Set Y.X)ᶜ).IsCartier := by
  obtain ⟨I, hI⟩ := exists_ideal_line hs
  have he : (Y.X.unitOpen s : Set Y.X)ᶜ = (I.support : Set Y.X) := by
    ext z
    change z ∉ Y.X.unitOpen s ↔ z ∈ I.support
    rw [hs.mem_unitOpen, mem_support_iff_stalk_ne_top, hI, Ne, Ideal.span_singleton_eq_top]
  rw [he]
  apply boundaryIdeal_support_isCartier (Y := Y)
  refine isCartier_of_dense (Y := Y) ?_ fun z ↦ ⟨_, hI z⟩
  rwa [← he, compl_compl]

section Irreducible
variable [IrreducibleSpace Y.X]

/-- A basis at every scheme point, with reduced Cartier boundary. An ample
line suffices; projectivity is not needed for this form. -/
theorem exists_affine_of_ample {L : Y.X.Line} (hL : L.IsAmple)
    (hU : IsOpen U) {x : Y.X} (hx : x ∈ U) :
    ∃ W : Y.X.Opens, x ∈ W ∧ IsAffineOpen W ∧ (W : Set Y.X) ⊆ U ∧
      (boundaryIdeal (W : Set Y.X)ᶜ).IsCartier := by
  obtain ⟨_, _, s, hs, hx', ha, hi⟩ :=
    hL.exists_unitOpen_le (U := ⟨U, hU⟩) (x := x) hx
  exact ⟨Y.X.unitOpen s, hx', ha, hi,
    unitOpen_compl_isCartier (Y := Y) hs ((Y.X.unitOpen s).isOpen.dense ⟨x, hx'⟩)⟩

variable [IsProjective Y.π]

/-- Keep any prescribed point of the good open. In particular there is no
need to take a scheme-theoretic union with the old boundary `D`. -/
theorem exists_boundary_at (hU : IsOpen U) (hD : U ⊆ Dᶜ) {x : Y.X} (hx : x ∈ U) :
    ∃ B : Set Y.X, IsClosed B ∧ (boundaryIdeal B).IsCartier ∧
      D ⊆ B ∧ Uᶜ ⊆ B ∧ x ∉ B := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple Y.π
  obtain ⟨W, hw, _, hi, hc⟩ := exists_affine_of_ample (Y := Y) hL.isAmple hU hx
  have hsub := Set.compl_subset_compl.mpr hi
  exact ⟨(W : Set Y.X)ᶜ, W.isOpen.isClosed_compl, hc,
    (Set.subset_compl_comm.mp hD).trans hsub, hsub, fun h ↦ h hw⟩

/-- Version for the support of a specified rational point; no algebraic
closedness is required if the point has already been supplied. -/
theorem exists_boundary_at_ratPt (hU : IsOpen U) (hD : U ⊆ Dᶜ)
    (p : Y.ratPt) (hp : p.val.support ∈ U) :
    ∃ B : Set Y.X, IsClosed B ∧ (boundaryIdeal B).IsCartier ∧
      D ⊆ B ∧ Uᶜ ⊆ B ∧ p.val.support ∉ B :=
  exists_boundary_at (Y := Y) hU hD hp

/-- No closedness or Cartier assumption on `D` is needed. -/
theorem exists_boundary (hU : IsOpen U) (hne : U.Nonempty) (hD : U ⊆ Dᶜ) :
    ∃ B : Set Y.X, IsClosed B ∧ (boundaryIdeal B).IsCartier ∧
      D ⊆ B ∧ Uᶜ ⊆ B ∧ Bᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨B, hb, hc, hi, hj, hx'⟩ := exists_boundary_at (Y := Y) hU hD hx
  exact ⟨B, hb, hc, hi, hj, x, hx'⟩

end Irreducible

/-- On a smooth scheme of dimension at most one, a dense open needs no
shrinking. Its complement is finite and its reduced ideal is Cartier. -/
theorem curve_compl_of_dense (hdim : topologicalKrullDim Y.X ≤ 1)
    (hU : IsOpen U) (hd : Dense U) :
    Uᶜ.Finite ∧ (boundaryIdeal Uᶜ).IsCartier := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType Y.π
  refine ⟨Positive.Modification.finite_complement hdim hU hd,
    isCartier_of_dense (Y := Y) ?_ fun x ↦ ?_⟩
  · rwa [coe_support_boundaryIdeal, hU.isClosed_compl.closure_eq, compl_compl]
  · have := Y.π.isRegularLocalRing x
    have := Y.π.isDomain_os x
    have : IsPrincipalIdealRing (Y.X.Os x) := by
      apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Y.X.Os x)).out 6 1).mp
      change IsLocalRing.embeddingDim (Y.X.Os x) ≤ 1
      have hx : Order.coheight x ≤ 1 :=
        WithBot.coe_le_coe.mp ((Scheme.coheight_le_dim x).trans hdim)
      rw [Scheme.coheight_of_regular] at hx
      exact_mod_cast hx
    exact Submodule.IsPrincipal.principal ((boundaryIdeal Uᶜ).stalk x)

/-- Exact exceptional boundary on an irreducible curve: take `B = Uᶜ`.
This retains every point of `U`, without assuming projectivity or finiteness. -/
theorem curve_boundary [IrreducibleSpace Y.X] (hdim : topologicalKrullDim Y.X ≤ 1)
    (hU : IsOpen U) (hne : U.Nonempty) (hD : U ⊆ Dᶜ) :
    IsClosed Uᶜ ∧ (boundaryIdeal Uᶜ).IsCartier ∧ D ⊆ Uᶜ ∧ Uᶜ.Finite := by
  obtain ⟨hf, hc⟩ := curve_compl_of_dense (Y := Y) hdim hU (hU.dense hne)
  exact ⟨hU.isClosed_compl, hc, Set.subset_compl_comm.mp hD, hf⟩

#print axioms isCartier_of_dense
#print axioms radical_isCartier
#print axioms boundaryIdeal_support_isCartier
#print axioms unitOpen_compl_isCartier
#print axioms exists_affine_of_ample
#print axioms exists_boundary_at
#print axioms exists_boundary_at_ratPt
#print axioms exists_boundary
#print axioms curve_compl_of_dense
#print axioms curve_boundary

end Positive.Active.Deng.ExceptionalDivisor
