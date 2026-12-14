import Q474.Geometry.Boundary
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Properties

/-!
The Jacobian at the generic point of a contracted divisor.

Unit volume gives a basis of the relative cotangent module, hence a chart.
An étale morphism would lift any chain of strict specializations ending at
the image of the divisor. Two steps contradict coheight one.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

open OAI.NumberTheory.Transcendence.Diff in
private theorem chart_of_strict_basis
    {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f} (s : φ.IsStrict)
    (hf : f.FormallySmooth) {ι : Type*} {z : ι → B}
    (b : Module.Basis ι B (rel φ).Omega) (hb : ∀ i, b i = (rel φ).dx (z i)) :
    f.FormalChart z := by
  let := f.toAlgebra
  have hs : Algebra.FormallySmooth A B := RingHom.formallySmooth_algebraMap.mp
    (show (algebraMap A B).FormallySmooth from hf)
  refine RingHom.FormalChart.of_basis hs (b.map (relEquiv (A := A) s).symm) ?_
  intro i
  rw [Module.Basis.map_apply, hb, relEquiv_symm_dx]

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {n : ℕ}

open OAI.NumberTheory.Transcendence.LogSch in
theorem chart_of_unit_volume (h : SmoothN f n) {x : X} {z : Fin n → X.Os x}
    (hu : IsUnit (h.volume x z)) : f.Chart x z := by
  have := h.smooth
  obtain ⟨b, hb⟩ := (h.cot.isUnit_volume_iff (cotangent.dx f x ∘ z)).mp hu
  exact ⟨(f.smoothAt x).fpAt, chart_of_strict_basis (unitsMap_strict f x)
    (f.smoothAt x).formal b (fun i => congrFun hb i)⟩

/-- Converse to the unit Jacobian assertion for smooth schemes of equal
relative dimension. No global birationality is needed. -/
theorem etaleAt_of_unit_jacobian (h : SmoothN f n) (k : SmoothN (p ≫ f) n)
    {y : Y} (hu : IsUnit (h.jacobian k (p := p) rfl y)) : p.EtaleAt y := by
  obtain ⟨z, c⟩ := h.exists_chart (p y)
  have hv : IsUnit (k.volume y (p.mapOs y ∘ z)) := by
    rw [h.volume_pull k (p := p) rfl]
    exact hu.mul ((h.volume_chart c).map (p.mapOs y))
  exact (chart_of_unit_volume k hv).etaleAt_of_comp c

/-- Two strict specializations downstairs force two strict specializations
upstairs whenever the map is étale at the final point. -/
theorem not_etaleAt_of_chain {y : Y} (hy : Order.coheight y ≤ 1)
    {a b : X} (hab : a ⤳ b) (hne : a ≠ b)
    (hby : b ⤳ p y) (hne' : b ≠ p y) : ¬ p.EtaleAt y := by
  intro he
  obtain ⟨U, hu, hflat⟩ := he.nhds
  obtain ⟨v, hv, ev⟩ := Flat.generalizingMap (U.ι ≫ p)
    (show b ⤳ (U.ι ≫ p) ⟨y, hu⟩ from hby)
  obtain ⟨w, hw, ew⟩ := Flat.generalizingMap (U.ι ≫ p)
    (show a ⤳ (U.ι ≫ p) v from ev.symm ▸ hab)
  have hvy : U.ι v ⤳ y := hv.map U.ι.continuous
  have hwv : U.ι w ⤳ U.ι v := hw.map U.ι.continuous
  have h₁ : y < U.ι v := lt_iff_le_not_ge.mpr ⟨hvy,
    fun e => hne' (ev.symm.trans (congrArg p (hvy.antisymm e).eq))⟩
  have h₂ : U.ι v < U.ι w := lt_iff_le_not_ge.mpr ⟨hwv,
    fun e => hne (ew.symm.trans ((congrArg p (hwv.antisymm e).eq).trans ev))⟩
  have hv' : 1 ≤ Order.coheight (U.ι v) := by
    have hzero : 0 ≤ Order.coheight (U.ι w) := bot_le
    simpa only [zero_add] using
      (add_le_add hzero (le_refl 1)).trans (Order.coheight_add_one_le h₂)
  have hbad := (add_le_add hv' (le_refl 1)).trans ((Order.coheight_add_one_le h₁).trans hy)
  exact (by decide : ¬ (1 + 1 : ENat) ≤ 1) hbad

/-- Use the strict specialization chain returned by `resolveGraphPair`.
The center lies in the torus but outside the retained open. -/
theorem not_etaleAt_over_deleted {T : Scheme.{0}} [IsIntegral T]
    {e : T ⟶ X} [IsOpenImmersion e] {U : T.Opens}
    (chain : ∀ x : T, x ∉ U → ∃ b : T, e b ∈ isoLocus p ∧
      genericPoint T ⤳ b ∧ genericPoint T ≠ b ∧ b ⤳ x ∧ b ≠ x)
    {y : Y} (hy : Order.coheight y ≤ 1) (inside : p y ∈ Set.range e)
    (deleted : p y ∉ Set.range (U.ι ≫ e)) : ¬ p.EtaleAt y := by
  obtain ⟨x, hx⟩ := inside
  have hout : x ∉ U := fun hu => deleted ⟨⟨x, hu⟩, hx⟩
  obtain ⟨b, _, hab, hne, hbx, hne'⟩ := chain x hout
  have hby : e b ⤳ p y := by
    rw [← hx]
    exact hbx.map e.continuous
  exact not_etaleAt_of_chain hy (hab.map e.continuous)
    (fun h => hne (e.isEmbedding.injective h)) hby
    (fun h => hne' (e.isEmbedding.injective (h.trans hx.symm)))

theorem nonunit_jacobian_of_chain (h : SmoothN f n) (k : SmoothN (p ≫ f) n)
    {y : Y} (hy : Order.coheight y ≤ 1)
    {a b : X} (hab : a ⤳ b) (hne : a ≠ b)
    (hby : b ⤳ p y) (hne' : b ≠ p y) :
    ¬ IsUnit (h.jacobian k (p := p) rfl y) :=
  fun hu => not_etaleAt_of_chain hy hab hne hby hne' (etaleAt_of_unit_jacobian h k hu)

section Interior

variable {K : Type} [Field K] {π : X ⟶ Sp K} {D : Set X} {E : Set Y}

/-- The actual comparison section from the logarithmic Vojta construction
vanishes on a contracted divisor over the interior. -/
theorem nonunit_discrepancy_of_chain
    (h : NCN π D n) (k : NCN (p ≫ π) E n) (t : Y.Raw)
    (eq : p.rawMap (boundarySection D) * t =
      boundarySection E * h.dim.jacobian k.dim (p := p) rfl)
    {y : Y} (hy : Order.coheight y ≤ 1) (hd : p y ∉ D)
    {a b : X} (hab : a ⤳ b) (hne : a ≠ b)
    (hby : b ⤳ p y) (hne' : b ≠ p y) :
    ¬ IsUnit (t y) := by
  intro ht
  have hD := (isUnit_boundarySection h.nc.isClosed h.nc.isCartier).mpr hd
  have hm : IsUnit ((p.rawMap (boundarySection D) * t) y) :=
    (hD.map (p.mapOs y)).mul ht
  rw [eq, Pi.mul_apply] at hm
  exact nonunit_jacobian_of_chain h.dim k.dim hy hab hne hby hne' (IsUnit.mul_iff.mp hm).2

/-- Construct the comparison section, with vanishing over all deleted
points of the torus at once. The divisors indexed by j are the original
hypersurfaces, separate from the ambient boundary D. -/
theorem discrepancy_vanishes_over_deleted
    [CharZero K] [IsIntegral X] {ι : Type} [Finite ι]
    (h : NCN π D n) (k : NCN (p ≫ π) E n) (s : Set.MapsTo p Eᶜ Dᶜ)
    {Z : ι → Scheme.{0}} [∀ i, IsIntegral (Z i)]
    (j : ∀ i, Z i ⟶ X) [∀ i, IsClosedImmersion (j i)]
    (hc : ∀ i, (j i).ker.IsCartier)
    (hd : ∀ i l, i ≠ l → ¬ Set.range (j i) ⊆ Set.range (j l))
    (hp : ∀ i, Set.range (j i) ≠ Set.univ) :
    ∃ t : Y.Raw, (logCanonical (p ≫ π) E / p.lineMap (logCanonical π D)).Reg t ∧
      p.rawMap (boundarySection D) * t =
        boundarySection E * h.dim.jacobian k.dim (p := p) rfl ∧
      ∀ y : Y, Order.coheight y ≤ 1 → p y ∉ D →
        p y ∉ isolatedOpen π (fun i => (j i).ker) → ¬ IsUnit (t y) := by
  have := h.dim.smooth
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k (p := p) rfl s
  refine ⟨t, ht, eq, fun y hy hi hx => ?_⟩
  obtain ⟨b, _, hb, hn, hby, hne⟩ := deletedPoint_chain (π := π) j hc hd hp hx
  exact nonunit_discrepancy_of_chain h k t eq hy hi hb hn hby hne

end Interior

section LogVolume

open logCotangent

variable {K : Type} [Field K] {π : X ⟶ Sp K} {E : Set Y}

/-- In the interior every member of the actual divisorial log structure
maps to a unit of the ordinary stalk. -/
theorem monoid_unit_interior {y : Y} (hy : y ∉ E) (m : MonoidAt E y) :
    IsUnit (α E y m) := by
  obtain ⟨s, hs, he⟩ := Y.exists_regAt (α E y m)
  have hm : s y ∈ LogSch.divisorialSub Y Eᶜ y := by
    rw [he]
    exact m.property
  rw [← he]
  exact ((LogSch.mem_divisorialSub Y Eᶜ hs).mp hm).self_of_nhds hy

/-- Differentiating a ratio is valid for any choice of its logarithmic
numerator and unit denominator at the point. -/
theorem dx_local_ratio (g : Y ⟶ Sp K) {y : Y} (a b : MonoidAt E y)
    (z : Y.Os y) (hb : IsUnit (α E y b)) (eq : α E y a = z * α E y b) :
    dx g E y z = z • (dlog g E y a - dlog g E y b) := by
  have hm : dx g E y (z * α E y b) =
      z • dx g E y (α E y b) + α E y b • dx g E y z :=
    ((logCotangent.family g E).diff.stalk y).dx_mul _ _
  have he := dx_α g E a
  rw [eq, hm, dx_α, mul_smul, smul_comm z (α E y b) (dlog g E y b),
    smul_comm z (α E y b) (dlog g E y a), ← smul_add] at he
  have hu : z • dlog g E y b + dx g E y z = z • dlog g E y a := by
    apply sub_eq_zero.mp
    apply hb.smul_eq_zero.mp
    rw [smul_sub, he, sub_self]
  rw [smul_sub, ← hu, add_sub_cancel_left]

/-- A unit logarithmic volume of unit ratios forces the ordinary
Jacobian volume to be a unit. -/
theorem unit_volume_of_log_ratios {g : Y ⟶ Sp K} (k : SNCN g E n)
    {y : Y} (hy : y ∉ E) (a b : Fin n → MonoidAt E y) (z : Fin n → Y.Os y)
    (eq : ∀ i, α E y (a i) = z i * α E y (b i)) (hu : ∀ i, IsUnit (z i))
    (det : IsUnit (k.logCot.volume y (fun i => dlog g E y (a i) - dlog g E y (b i)))) :
    IsUnit (k.dim.volume y z) := by
  have hvol : IsUnit (k.volume y z) := by
    have hv : k.volume y z = (∏ i, z i) *
        k.logCot.volume y (fun i => dlog g E y (a i) - dlog g E y (b i)) := by
      refine Eq.trans (congrArg (k.logCot.volume y) (funext fun i =>
        dx_local_ratio g (a i) (b i) (z i) (monoid_unit_interior hy _) (eq i))) ?_
      exact (k.logCot.volume y).map_smul_univ z
        (fun i => dlog g E y (a i) - dlog g E y (b i))
    rw [hv]
    have hz : ∀ s : Finset (Fin n), IsUnit (∏ i ∈ s, z i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact (hu i).mul ih
    exact (hz Finset.univ).mul det
  rw [k.volume_incl] at hvol
  exact (IsUnit.mul_iff.mp hvol).2

theorem etaleAt_of_unit_log_ratios (h : SmoothN π n) (k : SNCN (p ≫ π) E n)
    {y : Y} (hy : y ∉ E) (a b : Fin n → MonoidAt E y) (x : Fin n → X.Os (p y))
    (eq : ∀ i, α E y (a i) = p.mapOs y (x i) * α E y (b i))
    (hx : ∀ i, IsUnit (x i))
    (det : IsUnit (k.logCot.volume y (fun i =>
      dlog (p ≫ π) E y (a i) - dlog (p ≫ π) E y (b i)))) : p.EtaleAt y := by
  have hv := unit_volume_of_log_ratios k hy a b (p.mapOs y ∘ x) eq
    (fun i => (hx i).map (p.mapOs y)) det
  rw [h.volume_pull k.dim (p := p) rfl] at hv
  exact etaleAt_of_unit_jacobian h k.dim (IsUnit.mul_iff.mp hv).1

end LogVolume
end Q474.Geometry
