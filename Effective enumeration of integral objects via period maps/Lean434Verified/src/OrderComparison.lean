import PeriodSections

/-!
# Comparing divisorial and transverse analytic orders

At a point of just one component the stalk of the pullback ideal is a power
of the local equation. Restriction to a transverse analytic disc computes
its exponent. Equality with the coordinate product is needed only on the
punctured disc and up to an analytic unit.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
open Scheme.IdealSheafData
open scoped Topology ENat

namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

namespace OrderComparison

/-- Analytic representatives for the restriction of local functions to a disc.
Only the germs of the representatives must respect the ring operations. -/
structure DiscMap (R : Type) [CommRing R] where
  map : R →+* Filter.Germ (𝓝 (0 : ℂ)) ℂ
  eval : R → ℂ → ℂ
  analytic : ∀ f, AnalyticAt ℂ (eval f) 0
  germ : ∀ f, (↑(eval f) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) = map f

namespace DiscMap
variable {R : Type} [CommRing R] (A : DiscMap R) {f t : R}

theorem order_le_of_dvd (h : f ∣ t) :
    analyticOrderAt (A.eval f) 0 ≤ analyticOrderAt (A.eval t) 0 := by
  obtain ⟨g, rfl⟩ := h
  have he : A.eval (f * g) =ᶠ[𝓝 (0 : ℂ)] A.eval f * A.eval g := by
    rw [← Filter.Germ.coe_eq, Filter.Germ.coe_mul, A.germ, A.germ, A.germ, map_mul]
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (A.analytic f) (A.analytic g)]
  exact le_self_add

/-- Equality of principal ideals suffices, even without choosing the unit
relating their generators or assuming that the local ring is a domain. -/
theorem order_of_span_pow {r : ℕ} (h : Ideal.span {f} = Ideal.span {t ^ r})
    (ht : A.eval t 0 = 0) (hd : deriv (A.eval t) 0 ≠ 0) :
    analyticOrderAt (A.eval f) 0 = (r : ℕ∞) := by
  have h₁ : f ∣ t ^ r := Ideal.mem_span_singleton.mp (by rw [h]; exact Ideal.subset_span rfl)
  have h₂ : t ^ r ∣ f :=
    Ideal.mem_span_singleton.mp (by rw [← h]; exact Ideal.subset_span rfl)
  have he : A.eval (t ^ r) =ᶠ[𝓝 (0 : ℂ)] A.eval t ^ r := by
    rw [← Filter.Germ.coe_eq, Filter.Germ.coe_pow, A.germ, A.germ, map_pow]
  rw [le_antisymm (A.order_le_of_dvd h₁) (A.order_le_of_dvd h₂),
    analyticOrderAt_congr he, analyticOrderAt_pow (A.analytic t),
    (A.analytic t).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ht hd, nsmul_eq_mul, mul_one]

end DiscMap

variable {X Y : Scheme.{0}} {μ : X ⟶ Y} {E : Set Y} {ι : Type} [Fintype ι]
    {I : ι → X.IdealSheafData} {b : ι → ℕ} {i : ι} {x : X}

/-- At a point away from the other components, the global ideal identity
computes the principal ideal of the pulled-back local boundary equation. -/
theorem pullback_span (he : (boundaryIdeal E).comap μ = ∏ j, I j ^ b j)
    (hx : ∀ j, j ≠ i → x ∉ (I j).support) {t : X.Os x}
    (ht : (I i).stalk x = Ideal.span {t}) :
    ((boundaryIdeal E).comap μ).stalk x = Ideal.span {t} ^ b i := by
  classical
  rw [he, stalk_prod, Finset.prod_eq_single i]
  · rw [stalk_pow, ht]
  · intro j _ hj
    have hu : (I j).stalk x = ⊤ := by
      by_contra hn
      exact hx j hj ((mem_support_iff_stalk_ne_top _).mpr hn)
    rw [stalk_pow, hu, ← Ideal.one_eq_top, one_pow]
  · simp

/-- Analytic continuation across the centre gives an exact additive comparison. -/
theorem order_of_punctured_factor {f g u : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hu : AnalyticAt ℂ u 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z * u z) :
    analyticOrderAt g 0 + analyticOrderAt u 0 = analyticOrderAt f 0 := by
  have eq : f =ᶠ[𝓝 (0 : ℂ)] g * u :=
    (hf.frequently_eq_iff_eventually_eq (hg.mul hu)).mp he.frequently
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul hg hu]

/-- Local comparison data. The local equation `f` generates the *base* boundary
ideal. The factor `u` can include coordinates omitted from the chosen chart.
The multiplicity upstairs is not part of these data. -/
structure PullbackDisc (μ : X ⟶ Y) (E : Set Y) {n : ℕ} (φ : Fin n → ℂ → ℂ) where
  x : X
  A : DiscMap (X.Os x)
  f : Y.Os (μ x)
  boundary : (boundaryIdeal E).stalk (μ x) = Ideal.span {f}
  t : X.Os x
  centre : A.eval t 0 = 0
  transverse : deriv (A.eval t) 0 ≠ 0
  u : ℂ → ℂ
  analytic : AnalyticAt ℂ u 0
  compare : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A.eval (μ.mapOs x f) z = (∏ i, φ i z) * u z

namespace PullbackDisc

variable {n r : ℕ} {φ : Fin n → ℂ → ℂ} (d : PullbackDisc μ E φ)

/-- The missing factor accounts exactly for the difference in orders. -/
theorem order_add (ha : ∀ j, AnalyticAt ℂ (φ j) 0)
    (hs : ((boundaryIdeal E).comap μ).stalk d.x = Ideal.span {d.t} ^ r) :
    analyticOrderAt (∏ j, φ j) 0 + analyticOrderAt d.u 0 = (r : ℕ∞) := by
  rw [stalk_comap, d.boundary, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow] at hs
  refine (order_of_punctured_factor (d.A.analytic (μ.mapOs d.x d.f))
    (Finset.univ.analyticAt_prod fun j _ ↦ ha j) d.analytic ?_).trans
    (d.A.order_of_span_pow hs d.centre d.transverse)
  simpa only [Finset.prod_apply] using d.compare

/-- With all branches accounted for the comparison gives the exact order. -/
theorem order_eq (ha : ∀ j, AnalyticAt ℂ (φ j) 0)
    (hs : ((boundaryIdeal E).comap μ).stalk d.x = Ideal.span {d.t} ^ r)
    (hu : d.u 0 ≠ 0) : analyticOrderAt (∏ j, φ j) 0 = (r : ℕ∞) := by
  simpa only [d.analytic.analyticOrderAt_eq_zero.mpr hu, add_zero] using d.order_add ha hs

/-- The bound continues to hold for a subfamily of the analytic branches. -/
theorem order_le (ha : ∀ j, AnalyticAt ℂ (φ j) 0)
    (hs : ((boundaryIdeal E).comap μ).stalk d.x = Ideal.span {d.t} ^ r) :
    analyticOrderAt (∏ j, φ j) 0 ≤ (r : ℕ∞) :=
  le_trans le_self_add (d.order_add ha hs).le

/-- Compute the sum of the actual natural-number orders from the divisor
factorization and transversality on the one component through the centre. -/
theorem sum_eq (ha : ∀ j, AnalyticAt ℂ (φ j) 0)
    (he : (boundaryIdeal E).comap μ = ∏ j, I j ^ b j)
    (hx : ∀ j, j ≠ i → d.x ∉ (I j).support) (ht : (I i).stalk d.x = Ideal.span {d.t})
    (hu : d.u 0 ≠ 0) : (∑ j, analyticOrderNatAt (φ j) 0) = b i := by
  have e := d.order_eq ha (pullback_span he hx ht) hu
  have hf := (TransverseOrders.orders_of_product ha e.le).1
  rw [TransverseOrders.order_prod ha] at e
  have h : ((∑ j, analyticOrderNatAt (φ j) 0 : ℕ) : ℕ∞) = b i := by
    rw [Nat.cast_sum]
    simpa only [Nat.cast_analyticOrderNatAt (hf _)] using e
  exact_mod_cast h

end PullbackDisc

end OrderComparison

open OrderComparison

namespace AnalyticBoundary

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X} {L G : Type} [Group G] {k : L → ℕ}
    {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {M : BoundaryModel (D := D) p a U Y E}

/-- The group-theoretic alternatives of `AnalyticBoundary` for one chart. -/
def Detected {n : ℕ} (T : Fin n → G) (φ : Fin n → ℂ → ℂ) : Prop :=
  word T (fun i ↦ analyticOrderNatAt (φ i) 0) ≠ 1 ∨
    ∃ χ : Subgroup.closure (Set.range T) →* Multiplicative ℤ,
      (∀ i, 0 ≤ (χ (localGenerator T i)).toAdd) ∧
      ∃ i, φ i 0 = 0 ∧ 0 < (χ (localGenerator T i)).toAdd

/-- If the local equation has already been pulled back along the disc, its
identity off the centre and the nonvanishing of the unit suffice. The omitted
factor `g` may vanish. For a full set of branches take `g = 1`. -/
theorem of_punctured_equation (hloc : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
    ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c)) (g v u : ℂ → ℂ),
      AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ v 0 ∧ v 0 = 0 ∧ deriv v 0 ≠ 0 ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), (∏ j, P.φ j z) * g z = v z ^ r * u z) ∧
      P.Labels (c := c) T Q ∧ Detected (T c) P.φ) : AnalyticBoundary M T Q := by
  intro r hr
  obtain ⟨c, P, g, v, u, hg, hv, hv0, hd, hu, hu0, he, hl, hn⟩ := hloc r hr
  refine ⟨c, P, TransverseOrders.product_bound_of_equation P.analytic hg hv hv0 hd hu hu0 ?_,
    hl, hn⟩
  have hp : AnalyticAt ℂ (∏ j, P.φ j) 0 :=
    Finset.univ.analyticAt_prod fun j _ ↦ P.analytic j
  have eq : (∏ j, P.φ j) * g =ᶠ[𝓝[≠] (0 : ℂ)] v ^ r * u := by
    simpa only [EventuallyEq, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply] using he
  have hc := ((hp.mul hg).frequently_eq_iff_eventually_eq ((hv.pow r).mul hu)).mp eq.frequently
  simpa only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply] using hc

/-- A power identity of ideals at the centre suffices for the order test.
The analytic comparison may have a vanishing extra factor. -/
theorem of_pullback (hloc : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
    ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
      (d : PullbackDisc M.μ.hom E P.φ),
      ((boundaryIdeal E).comap M.μ.hom).stalk d.x = Ideal.span {d.t} ^ r ∧
      P.Labels (c := c) T Q ∧ Detected (T c) P.φ) : AnalyticBoundary M T Q := by
  intro r hr
  obtain ⟨c, P, d, hs, hl, hn⟩ := hloc r hr
  exact ⟨c, P, d.order_le P.analytic hs, hl, hn⟩

/-- In a single SNC presentation, use just one component of minimal multiplicity.
The other components miss the centre, so the local power identity is automatic.
There is no disc to supply when the boundary has no components. -/
theorem of_presentation {ι : Type} [Fintype ι] {I : ι → M.Z.X.IdealSheafData} {b : ι → ℕ}
    (hs : (M.μ.hom ≫ Y.π).SNC I) (hir : ∀ i, IsIrreducible ((I i).support : Set M.Z.X))
    (hu : ∀ x, M.μ.hom x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (he : (boundaryIdeal E).comap M.μ.hom = ∏ j, I j ^ b j)
    (hloc : Nonempty ι → ∃ i, IsLeast (Set.range b) (b i) ∧
      ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
        (d : PullbackDisc M.μ.hom E P.φ),
        (∀ j, j ≠ i → d.x ∉ (I j).support) ∧ (I i).stalk d.x = Ideal.span {d.t} ∧
        P.Labels (c := c) T Q ∧ Detected (T c) P.φ) : AnalyticBoundary M T Q := by
  apply of_pullback
  intro r hr
  rw [boundaryOrders_eq_range hs hir hu he] at hr
  obtain ⟨j, _⟩ := hr.1
  obtain ⟨i, hi, c, P, d, hx, ht, hl, hn⟩ := hloc ⟨j⟩
  rw [hr.unique hi]
  exact ⟨c, P, d, pullback_span he hx ht, hl, hn⟩

end AnalyticBoundary

#print axioms OrderComparison.DiscMap.order_le_of_dvd
#print axioms OrderComparison.DiscMap.order_of_span_pow
#print axioms OrderComparison.pullback_span
#print axioms OrderComparison.order_of_punctured_factor
#print axioms OrderComparison.PullbackDisc.order_add
#print axioms OrderComparison.PullbackDisc.order_eq
#print axioms OrderComparison.PullbackDisc.order_le
#print axioms OrderComparison.PullbackDisc.sum_eq
#print axioms AnalyticBoundary.of_punctured_equation
#print axioms AnalyticBoundary.of_pullback
#print axioms AnalyticBoundary.of_presentation

end
end Positive
