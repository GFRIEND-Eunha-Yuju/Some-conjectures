import HiggsPeriodSections
import Mathlib.Analysis.Calculus.LHopital
import HiggsSelectedAxes
import DengRemovable
import DengSNC
import DengOffFrame
import ArcExtension
import PolarizedCurvature
import FlagIsometry
import QuotientLift
import QuotientFlatGluing
import ImmersedMetric
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy

/-! # Local Plücker frames of a selected period map (§4.2)

An inverse branch of the finite étale patch takes a neighbourhood of each
quotient point into one of the *given* period charts. Inside a graph hood,
transport a single basis of each central filtration step by the graph operator.
The resulting minors are holomorphic on the neighbourhood, not algebraic
sections on a compactification. For any pointwise spanning rows on a chosen
branch, their normalized products agree with pullbacks of holomorphic base
coordinates. At first order it is enough for each differentiable row to lie
in its step on a set with spanning tangent cone, with different samples for
different rows. The homogeneous jet comparison permits dependent rows.
No global choice of a period lift is made.
For a countable polarized action we obtain one change of marking on an
overlap germ and compare the local frames, their minors and four-point
Levi limits. No descent of a line through stabilizers is assumed.
For the actual effective centralizer flags of §4.2, the quotient sheets
come with their own strict transition maps. We use these, not arbitrary
translates of the original lift, for the determinant cocycle. On the smooth
open patch the local negative log squared lengths recover a single Hermitian
form, with null directions detected by the original Plücker ratios.
A single-valued horizontal disc admits a unique removable extension in flags;
for a punctured disc in one sheet we construct Plücker data at the limit.
For the Tate-twisted centralizer we can also cross sheets: a positive meridian
fixing the chosen frame gives a single marked model, a unique extended flag
and normalized bases at its jumps. On a product of punctured discs the
corresponding test uses each coordinate loop. Joint analytic extension of
horizontal flags follows from tube estimates and division along hyperplanes,
not just from existence of separate limits. On resolved overlaps `factor` uses all
steps for the metric, whereas `jumpFactor` transports only the strict-jump minors
in `System.Index` and requires a transported ambient basis. This is not a trivialization
of the original multivalued period map or an algebraic extension of its sections.
The graph metric gives smooth closed curvature two-forms in analytic coordinates;
we check the change of coordinates, the normalization on complex lines, and the
vanishing test by derivatives of exchange minors on that same open locus.
At a removed component, under explicit hypotheses on the corrected *ambient*
space, a fixed system of linear readouts supplies a common normalized volume
on all nearby marked charts. In SNC coordinates, a sub-first-pole inverse
estimate for the corrected subspaces gives jointly analytic frame germs by
Cramer interpolation and removal. Separate little-o tests on normal discs
also suffice when the same projection is injective on the punctured set.
Alternatively, a one-sided oscillation test on normal circles and an upper
rank bound on the positive radial slice suffice; no radial limit is required.
For a family of constant rank we need only test circles belonging to a
smallest normal coordinate, including ties. The proof contracts the still
unassigned coordinates together, in decreasing order of their target radii.
The normalized minors agree for every basis of each such fibre; no algebraic
extension is inferred from this.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M}

/-- Ranks belong to a chart centre, not to the unmarked model. -/
abbrev stepRank (B : Flag M) (p : ℤ) : ℕ := finrank ℂ (B.fil p)

/-- In a graph hood, projection back to the central step inverts the graph. -/
def graphEquiv (h : Q ∈ B.hood) (p : ℤ) : B.fil p ≃ₗ[ℂ] Q.fil p where
  toFun v := ⟨B.graph Q p v, B.graph_mem Q p v⟩
  invFun w := ⟨B.P p w, B.P_mem p w⟩
  left_inv v := Subtype.ext ((Flag.P_graph h p v).trans (B.P_eq v.property))
  right_inv w := Subtype.ext (Flag.injOn_P (Flag.hood_close h p)
    (B.graph_mem Q p (B.P p w)) w.property ((Flag.P_graph h p _).trans (B.P_P p w)))
  map_add' v w := Subtype.ext (map_add (B.graph Q p) (v : V) (w : V))
  map_smul' c v := Subtype.ext (map_smul (B.graph Q p) c (v : V))

theorem stepRank_eq (h : Q ∈ B.hood) (p : ℤ) : stepRank Q p = stepRank B p :=
  (graphEquiv h p).finrank_eq.symm

/-- The central basis is fixed as `Q` varies. This formula needs no extension
of a basis chosen separately at each point. -/
def graphFrame (B Q : Flag M) (p : ℤ) (i : Fin (stepRank B p)) : V :=
  B.graph Q p (finBasis ℂ (B.fil p) i)

theorem graphFrame_basis (h : Q ∈ B.hood) (p : ℤ) :
    LinearIndependent ℂ (graphFrame B Q p) ∧
    Submodule.span ℂ (Set.range (graphFrame B Q p)) = Q.fil p := by
  let e := (finBasis ℂ (B.fil p)).map (graphEquiv h p)
  have hf : graphFrame B Q p = (Q.fil p).subtype ∘ e := rfl
  rw [hf]
  refine ⟨e.linearIndependent.map' _ (Q.fil p).ker_subtype, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Each entry of the matrix is one of the scalar probes defining the
holomorphic structure on the period domain. -/
theorem hol_graph_entry (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps)
    (i : Fin (stepRank B p)) (l : V →ₗ[ℂ] ℂ) :
    HolAt (fun R => l (graphFrame B R p i)) Q := by
  let v : V := finBasis ℂ (B.fil p) i
  let pr : (M.steps → Op V) →L[ℂ] Op V := ContinuousLinearMap.proj ⟨p,hp⟩
  let ev := ContinuousLinearMap.apply ℂ V v
  let l' : StrongDual ℂ (M.steps → Op V) := l.toContinuousLinearMap.comp (ev.comp pr)
  exact flag_probe_hol (B,l') h

/-- Holomorphic maximal minors, also in rank zero. -/
theorem hol_graph_minor (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps)
    {m : ℕ} (b : Basis (Fin m) ℂ V) (j : Fin (stepRank B p) → Fin m) :
    HolAt (fun R => minor b (graphFrame B R p) j) Q := by
  simp only [minor, Matrix.det_apply', Matrix.of_apply]
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  exact fun k _ => hol_graph_entry h hp (σ k) (b.coord (j k))

variable {m : ℕ}

/-- Segre product of the maximal minors of the moving bases, with the same
indexing as the algebraic determinant system. No bundle is required here. -/
def graphCoordinate (b : Basis (Fin m) ℂ V) (B Q : Flag M) (a : System.Index B m) : ℂ :=
  ∏ p : ↥(jumps B), minor b (graphFrame B Q p.val) (a p)

theorem hol_graphCoordinate (h : Q ∈ B.hood) (b : Basis (Fin m) ℂ V)
    (a : System.Index B m) : HolAt (fun R => graphCoordinate b B R a) Q := by
  unfold graphCoordinate
  apply RegAt.prod
  exact fun p _ => hol_graph_minor h (Finset.mem_filter.mp p.property).1 b (a p)

theorem exists_graphCoordinate_ne (h : Q ∈ B.hood) (b : Basis (Fin m) ℂ V) :
    ∃ a, graphCoordinate b B Q a ≠ 0 := by
  choose a ha using fun p : ↥(jumps B) => exists_minor b (graphFrame_basis h p.val).1
  exact ⟨a, Finset.prod_ne_zero_iff.mpr (fun p _ => ha p)⟩

/-- The projective product separates flags in the hood, even if there are
repeated filtration steps or there are no strict positive-rank drops. -/
theorem flag_eq_of_graphCoordinate {R : Flag M} (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    {b : Basis (Fin m) ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ a, graphCoordinate b B Q a = c * graphCoordinate b B R a) : Q = R := by
  obtain ⟨a,hn⟩ := exists_graphCoordinate_ne hq b
  apply ext_jumps hq hr
  intro i hi
  let p : ↥(jumps B) := ⟨i,hi⟩
  obtain ⟨hne,d,hd,he⟩ := projective_factor (κ := fun p : ↥(jumps B) =>
    Fin (stepRank B p.val) → Fin m) (fun p => minor b (graphFrame B Q p.val))
    (fun p => minor b (graphFrame B R p.val)) a hn hc h p
  exact (graphFrame_basis hq i).2.symm.trans
    ((span_eq_of_minors hd hne he).trans (graphFrame_basis hr i).2)

section Exchange
variable {n : ℕ}

omit [FiniteDimensional ℂ V] in
private theorem minor_update (b : Basis (Fin m) ℂ V) (v : Fin n → V) (a : Fin n → Fin m)
    (i : Fin n) (k : Fin m) :
    minor b v (Function.update a i k) =
      (Matrix.of fun l j ↦ b.coord (a j) (v l)).cramer (fun l ↦ b.coord k (v l)) i := by
  rw [minor, Matrix.cramer_apply]
  apply congrArg Matrix.det
  ext l j
  by_cases h : j = i
  · subst j
    rw [Matrix.of_apply, Function.update_self, Matrix.updateCol_self]
  · rw [Matrix.of_apply, Function.update_of_ne h, Matrix.updateCol_ne h, Matrix.of_apply]

omit [FiniteDimensional ℂ V] in
/-- Cramer's rule in a fixed affine chart. The matrix on the right has entries
obtained by replacing one column of the pivot; the ordered minor on the left
can have any number of columns different from the pivot. -/
theorem minor_ratio_eq_det (b : Basis (Fin m) ℂ V) (v : Fin n → V) (a k : Fin n → Fin m)
    (ha : minor b v a ≠ 0) :
    minor b v k / minor b v a =
      (Matrix.of fun i j ↦ minor b v (Function.update a i (k j)) / minor b v a).det := by
  let A := Matrix.of fun l j ↦ b.coord (a j) (v l)
  change A.det ≠ 0 at ha
  let C := Matrix.of fun l j ↦ b.coord (k j) (v l)
  let R := Matrix.of fun i j ↦ minor b v (Function.update a i (k j)) / minor b v a
  have he : A * R = C := by
    ext l j
    rw [Matrix.mul_apply]
    simp only [R, Matrix.of_apply, minor_update, ← mul_div_assoc, ← Finset.sum_div]
    change (∑ i, A l i * A.cramer (fun r ↦ C r j) i) / A.det = C l j
    rw [← Matrix.mulVec_apply_eq_sum, Matrix.mulVec_cramer, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ ha]
  change C.det / A.det = R.det
  rw [← he, Matrix.det_mul, mul_div_cancel_left₀ _ ha]

omit [FiniteDimensional ℂ V] in
/-- Replacing a pivot column by another pivot column contributes only a
Kronecker delta. One need only compare columns outside the pivot. -/
theorem minor_ratio_eq_of_exchange (b : Basis (Fin m) ℂ V) {v w : Fin n → V}
    {a : Fin n → Fin m} (hv : minor b v a ≠ 0) (hw : minor b w a ≠ 0)
    (h : ∀ i k, k ∉ Set.range a → minor b v (Function.update a i k) / minor b v a =
      minor b w (Function.update a i k) / minor b w a) (k : Fin n → Fin m) :
    minor b v k / minor b v a = minor b w k / minor b w a := by
  rw [minor_ratio_eq_det b v a k hv, minor_ratio_eq_det b w a k hw]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hk : k j ∈ Set.range a
  · obtain ⟨r,hr⟩ := hk
    rw [← hr]
    by_cases hri : r = i
    · subst r
      rw [Function.update_eq_self, div_self hv, div_self hw]
    · have hz (u : Fin n → V) : minor b u (Function.update a i (a r)) = 0 := by
        rw [minor_update, Matrix.cramer_apply]
        exact Matrix.det_updateCol_eq_zero (M := Matrix.of fun l j ↦ b.coord (a j) (u l)) hri
      rw [hz, hz, zero_div, zero_div]
  · exact h i (k j) hk

/-- A proper single-column change at exactly one filtration jump. -/
abbrev Exchange (a : System.Index B m) :=
  Σ p : ↥(jumps B), Fin (stepRank B p.val) × {k : Fin m // k ∉ Set.range (a p)}

def Exchange.index {a : System.Index B m} (s : Exchange a) : System.Index B m :=
  Function.update a s.1 (Function.update (a s.1) s.2.1 s.2.2.val)

/-- Retain one denominator and only the proper single-column exchanges. -/
def exchangeIndex (a : System.Index B m) : Option (Exchange a) → System.Index B m
  | none => a
  | some s => s.index

/-- Product of ordered minors for arbitrary rows, e.g. a transported basis or
an algebraic system reduced in independently chosen stalk bases. -/
def frameProduct (b : Basis (Fin m) ℂ V) (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V)
    (a : System.Index B m) : ℂ := ∏ p, minor b (v p) (a p)

omit [FiniteDimensional ℂ V] in
/-- On the Segre chart all the unchanged factors cancel. -/
theorem exchange_ratio {a : System.Index B m}
    (f : ∀ p : ↥(jumps B), (Fin (stepRank B p.val) → Fin m) → ℂ)
    (ha : ∏ p, f p (a p) ≠ 0) (s : Exchange a) :
    (∏ p, f p (s.index p)) / (∏ p, f p (a p)) =
      f s.1 (Function.update (a s.1) s.2.1 s.2.2.val) / f s.1 (a s.1) := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single_of_mem s.1 (Finset.mem_univ _)]
  · rw [Exchange.index, Function.update_self]
  · intro q hq hne
    rw [Exchange.index, Function.update_of_ne hne, div_self (Finset.prod_ne_zero_iff.mp ha q hq)]

omit [FiniteDimensional ℂ V] in
/-- All the affine Plücker ratios are determined by the proper exchanges.
No independence or nonvanishing other than the two pivot values is needed. -/
theorem frameProduct_ratio_eq {a : System.Index B m} {b : Basis (Fin m) ℂ V}
    {v w : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V}
    (hv : frameProduct b v a ≠ 0) (hw : frameProduct b w a ≠ 0)
    (h : ∀ s : Exchange a, frameProduct b v s.index / frameProduct b v a =
      frameProduct b w s.index / frameProduct b w a) (k : System.Index B m) :
    frameProduct b v k / frameProduct b v a = frameProduct b w k / frameProduct b w a := by
  unfold frameProduct at *
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  apply minor_ratio_eq_of_exchange b (Finset.prod_ne_zero_iff.mp hv p hp)
    (Finset.prod_ne_zero_iff.mp hw p hp)
  intro i l hl
  let s : Exchange a := ⟨p,i,l,hl⟩
  exact (exchange_ratio (fun q ↦ minor b (v q)) hv s).symm.trans
    ((h s).trans (exchange_ratio (fun q ↦ minor b (w q)) hw s))

/-- Affine coordinates from proper exchanges already separate the actual flags. -/
theorem flag_eq_of_exchange {R : Flag M} (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    {b : Basis (Fin m) ℂ V} {a : System.Index B m}
    (hv : graphCoordinate b B Q a ≠ 0) (hw : graphCoordinate b B R a ≠ 0)
    (h : ∀ s : Exchange a, graphCoordinate b B Q s.index / graphCoordinate b B Q a =
      graphCoordinate b B R s.index / graphCoordinate b B R a) : Q = R := by
  apply flag_eq_of_graphCoordinate hq hr (div_ne_zero hv hw)
  intro k
  have he := frameProduct_ratio_eq (v := fun p ↦ graphFrame B Q p.val)
    (w := fun p ↦ graphFrame B R p.val) (a := a) (b := b) hv hw h k
  rw [div_mul_eq_mul_div, eq_div_iff hw, mul_comm (graphCoordinate b B Q a)]
  exact (div_eq_div_iff hv hw).mp he

/-- Restricted ambient coordinates at a nonzero pivot form a basis of the
actual dual filtration step. In that basis every restricted coordinate has
the predicted single-column ratios, without an evaluation hypothesis. -/
theorem flag_dual_basis (h : Q ∈ B.hood) (p : ℤ) (b : Basis (Fin m) ℂ V)
    {a : Fin (stepRank B p) → Fin m} (ha : minor b (graphFrame B Q p) a ≠ 0) :
    ∃ e : Basis (Fin (stepRank B p)) ℂ (Dual ℂ (Q.fil p)),
      (∀ i, e i = (Q.fil p).dualRestrict (b.coord (a i))) ∧
      ∀ i k, e.coord i ((Q.fil p).dualRestrict (b.coord k)) =
        minor b (graphFrame B Q p) (Function.update a i k) / minor b (graphFrame B Q p) a := by
  let v := graphFrame B Q p
  let W := Q.fil p
  let f := fun k ↦ W.dualRestrict (b.coord k)
  let u := fun i ↦ f (a i)
  let r := fun k i ↦ minor b v (Function.update a i k) / minor b v a
  have hexpand (k) : ∑ i, r k i • u i = f k := by
    let A := Matrix.of fun l j ↦ b.coord (a j) (v l)
    let d := fun l ↦ b.coord k (v l)
    have hA : A.det ≠ 0 := ha
    apply ((finBasis ℂ (B.fil p)).map (graphEquiv h p)).ext
    intro l
    rw [LinearMap.sum_apply]
    change (∑ i, r k i * b.coord (a i) (v l)) = d l
    simp only [r, minor_update, div_mul_eq_mul_div, ← Finset.sum_div]
    change (∑ i, A.cramer d i * A l i) / A.det = d l
    simp_rw [mul_comm (A.cramer d _) _]
    rw [← Matrix.mulVec_apply_eq_sum, Matrix.mulVec_cramer, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ hA]
  have hrest : Function.Surjective W.dualRestrict :=
    LinearMap.dualMap_surjective_of_injective W.subtype_injective
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range u) := by
    rw [← LinearMap.range_eq_top.mpr hrest, ← Submodule.map_top, ← b.dualBasis.span_eq,
      Submodule.map_span, Basis.coe_dualBasis]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨r k,hexpand k⟩
  have hc : Fintype.card (Fin (stepRank B p)) = finrank ℂ (Dual ℂ W) := by
    rw [Fintype.card_fin, Subspace.dual_finrank_eq]
    exact (stepRank_eq h p).symm
  let e := Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspan hc) hspan
  have he (i) : e i = u i := Basis.mk_apply _ _ i
  refine ⟨e,he,fun i k ↦ ?_⟩
  have hrep : e.equivFun.symm (r k) = f k := by
    simp only [Basis.equivFun_symm_apply, he, hexpand]
  change e.coord i (f k) = r k i
  rw [← hrep, Basis.coord_equivFun_symm]

end Exchange

section PivotFrame
variable {b : Basis (Fin m) ℂ V} {a : System.Index B m}

private theorem pivot_ne (ha : graphCoordinate b B Q a ≠ 0) (p : ↥(jumps B)) :
    minor b (graphFrame B Q p.val) (a p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ _)

/-- A normalized frame for *any* filtration step, including the top, rank zero,
and repeated steps. The pivot is local to this step. -/
def stepFrame (b : Basis (Fin m) ℂ V) (B Q : Flag M) (p : ℤ)
    (u : Fin (stepRank B p) → Fin m) (i : Fin (stepRank B p)) : V :=
  b.equivFun.symm fun k ↦ minor b (graphFrame B Q p) (Function.update u i k) /
    minor b (graphFrame B Q p) u

theorem stepFrame_basis (h : Q ∈ B.hood) {p : ℤ} {u : Fin (stepRank B p) → Fin m}
    (hu : minor b (graphFrame B Q p) u ≠ 0) :
    ∃ e : Basis (Fin (stepRank B p)) ℂ (Q.fil p),
      (∀ i, (e i : V) = stepFrame b B Q p u i) ∧
      ∀ i j, b.coord (u j) (stepFrame b B Q p u i) = if i = j then 1 else 0 := by
  obtain ⟨d,hd,hr⟩ := flag_dual_basis h p b hu
  let e := d.dualBasis.map (Module.evalEquiv ℂ (Q.fil p)).symm
  have he (i k) : b.coord k (e i : V) =
      d.coord i ((Q.fil p).dualRestrict (b.coord k)) := by
    change Module.evalEquiv ℂ (Q.fil p) (e i) ((Q.fil p).dualRestrict (b.coord k)) = _
    rw [show e i = (Module.evalEquiv ℂ (Q.fil p)).symm (d.dualBasis i) from rfl,
      LinearEquiv.apply_symm_apply, Basis.dualBasis_apply, Basis.coord_apply]
  have hv (i) : (e i : V) = stepFrame b B Q p u i := by
    apply b.ext_elem
    intro k
    rw [← Basis.coord_apply, ← Basis.coord_apply, he, hr, stepFrame, Basis.coord_equivFun_symm]
  refine ⟨e,hv,fun i j ↦ ?_⟩
  rw [← hv, he, ← hd, Basis.coord_apply, Basis.repr_self_apply]
  simp only [eq_comm]

/-- Equality for each ordered minor separately; no unknown determinant factor. -/
theorem stepFrame_eval {p : ℤ} {u : Fin (stepRank B p) → Fin m}
    (hu : minor b (graphFrame B Q p) u ≠ 0) (k : Fin (stepRank B p) → Fin m) :
    minor b (stepFrame b B Q p u) k =
      minor b (graphFrame B Q p) k / minor b (graphFrame B Q p) u := by
  rw [minor_ratio_eq_det b _ _ _ hu]
  simp only [minor, stepFrame, Basis.coord_equivFun_symm]

/-- Holomorphic in every fixed ambient covector, not only in pivot coordinates. -/
theorem hol_stepFrame_entry (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps)
    {u : Fin (stepRank B p) → Fin m} (hu : minor b (graphFrame B Q p) u ≠ 0)
    (i : Fin (stepRank B p)) (l : V →ₗ[ℂ] ℂ) :
    HolAt (fun R ↦ l (stepFrame b B R p u i)) Q := by
  simp only [stepFrame, Basis.equivFun_symm_apply, map_sum, map_smul, smul_eq_mul]
  apply RegAt.sum
  intro k _
  exact ((hol_graph_minor h hp b _).div (hol_graph_minor h hp b u) hu).mul regAt_const

/-- The normalized *primal* frame in the ambient space. No point-dependent
basis is chosen to define this function. It is used only where the pivot is nonzero. -/
def pivotFrame (b : Basis (Fin m) ℂ V) (a : System.Index B m) (Q : Flag M)
    (p : ↥(jumps B)) (i : Fin (stepRank B p.val)) : V :=
  stepFrame b B Q p.val (a p) i

/-- The rows are a basis of the actual subspace, not just vectors whose
minor ratios have been prescribed. The pivot submatrix is the identity. -/
theorem pivotFrame_basis (h : Q ∈ B.hood) (ha : graphCoordinate b B Q a ≠ 0)
    (p : ↥(jumps B)) :
    ∃ e : Basis (Fin (stepRank B p.val)) ℂ (Q.fil p.val),
      (∀ i, (e i : V) = pivotFrame b a Q p i) ∧
      ∀ i j, b.coord (a p j) (pivotFrame b a Q p i) = if i = j then 1 else 0 :=
  stepFrame_basis h (pivot_ne ha p)

/-- All affine ratios are literal products of determinants of these rows.
In particular, there is no unspecified nonvanishing change of scale. -/
theorem pivotFrame_eval (ha : graphCoordinate b B Q a ≠ 0) (j : System.Index B m) :
    frameProduct b (pivotFrame b a Q) j = graphCoordinate b B Q j / graphCoordinate b B Q a := by
  unfold frameProduct graphCoordinate
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  exact stepFrame_eval (pivot_ne ha p) (j p)

/-- Projection along the flag step onto the subspace of vanishing pivot coordinates. -/
def transverse (b : Basis (Fin m) ℂ V) (a : System.Index B m) (Q : Flag M)
    (p : ↥(jumps B)) : V →ₗ[ℂ] V :=
  LinearMap.id - ∑ i, (b.coord (a p i)).smulRight (pivotFrame b a Q p i)

theorem transverse_apply (b : Basis (Fin m) ℂ V) (a : System.Index B m) (Q : Flag M)
    (p : ↥(jumps B)) (v : V) : transverse b a Q p v =
      v - ∑ i, b.coord (a p i) v • pivotFrame b a Q p i := by
  simp only [transverse, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply]

theorem transverse_zero (h : Q ∈ B.hood) (ha : graphCoordinate b B Q a ≠ 0)
    (p : ↥(jumps B)) {v : V} (hv : v ∈ Q.fil p.val) : transverse b a Q p v = 0 := by
  obtain ⟨e,he,hδ⟩ := pivotFrame_basis h ha p
  have hz : (transverse b a Q p).comp (Q.fil p.val).subtype = 0 := by
    apply e.ext
    intro i
    change transverse b a Q p (e i) = 0
    rw [he, transverse_apply]
    simp [hδ, ite_smul]
  exact LinearMap.congr_fun hz ⟨v,hv⟩

theorem transverse_fixed (p : ↥(jumps B)) {v : V} (hv : ∀ j, b.coord (a p j) v = 0) :
    transverse b a Q p v = v := by simp [transverse_apply, hv]

variable {n : ℕ} {F : Cn n → Flag M} {z : Cn n}

private theorem eventually_pivot (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) :
    ∀ᶠ y in 𝓝 z, F y ∈ B.hood ∧ graphCoordinate b B (F y) a ≠ 0 := by
  refine Eventually.and ?_ (((hol_graphCoordinate h b a).comp hF).continuousAt.eventually_ne ha)
  change ∀ᶠ y in 𝓝 z, ∀ p ∈ M.steps, dist ((F y).P p) (B.P p) < 1
  apply (eventually_all_finset _).mpr
  intro p hp
  exact (((Flag.continuous_P p).continuousAt.comp hF.continuousAt).dist
    continuousAt_const).eventually (gt_mem_nhds (h p hp))

/-- After a holomorphic pullback, each row is a genuine analytic section of
its filtration step near the point. No horizontality is used. -/
theorem pivotFrame_section (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (p : ↥(jumps B)) (i : Fin (stepRank B p.val)) :
    IsSection (fun y ↦ (F y).fil) z p.val (fun y ↦ pivotFrame b a (F y) p i) := by
  constructor
  · let r := fun y k ↦ minor b (graphFrame B (F y) p.val) (Function.update (a p) i k) /
        minor b (graphFrame B (F y) p.val) (a p)
    have hr : AnalyticAt ℂ r z := by
      apply analyticAt_pi_iff.mpr
      intro k
      have hm (j) := (hol_graph_minor h (Finset.mem_filter.mp p.property).1 b j).comp hF
      exact ((hm (Function.update (a p) i k)).div (hm (a p)) (pivot_ne ha p)).analyticAt
    exact (b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hr
  · filter_upwards [eventually_pivot hF h ha] with y hy
    obtain ⟨e,he,_⟩ := pivotFrame_basis hy.1 hy.2 p
    exact he i ▸ (e i).property

/-- In the normalized frame, the pivot coordinates are locally constant. -/
theorem pivotFrame_derivative (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (p : ↥(jumps B)) (i j : Fin (stepRank B p.val))
    (u : Cn n) : b.coord (a p j) (fderiv ℂ (fun y ↦ pivotFrame b a (F y) p i) z u) = 0 := by
  let l := (b.coord (a p j)).toContinuousLinearMap
  let v := fun y ↦ pivotFrame b a (F y) p i
  have he : l ∘ v =ᶠ[𝓝 z] fun _ ↦ if i = j then (1 : ℂ) else 0 := by
    filter_upwards [eventually_pivot hF h ha] with y hy
    exact (pivotFrame_basis hy.1 hy.2 p).choose_spec.2 i j
  have hd := (l.hasFDerivAt.comp z (pivotFrame_section hF h ha p i).hol.differentiableAt.hasFDerivAt).fderiv
  have hz := he.fderiv_eq (𝕜 := ℂ)
  rw [hd, fderiv_const_apply] at hz
  exact DFunLike.congr_fun hz u

/-- A proper exchange is an ambient coordinate of one normalized row,
so its differential reads the corresponding component of that row's jet. -/
theorem exchange_derivative (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (s : Exchange a) (u : Cn n) :
    fderiv ℂ (fun y ↦ graphCoordinate b B (F y) s.index / graphCoordinate b B (F y) a) z u =
      b.coord s.2.2.val (fderiv ℂ (fun y ↦ pivotFrame b a (F y) s.1 s.2.1) z u) := by
  let l := (b.coord s.2.2.val).toContinuousLinearMap
  let v := fun y ↦ pivotFrame b a (F y) s.1 s.2.1
  have he : (fun y ↦ graphCoordinate b B (F y) s.index / graphCoordinate b B (F y) a)
      =ᶠ[𝓝 z] l ∘ v := by
    filter_upwards [eventually_pivot hF h ha] with y hy
    change _ = b.coord s.2.2.val (pivotFrame b a (F y) s.1 s.2.1)
    rw [pivotFrame, stepFrame, Basis.coord_equivFun_symm]
    exact exchange_ratio (fun p ↦ minor b (graphFrame B (F y) p.val)) hy.2 s
  rw [he.fderiv_eq, (l.hasFDerivAt.comp z
    (pivotFrame_section hF h ha s.1 s.2.1).hol.differentiableAt.hasFDerivAt).fderiv]
  rfl

/-- The derivative of a section modulo the step is the linear combination of
normalized row derivatives with the *values* of its pivot coordinates. -/
theorem section_derivative_mod (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (p : ↥(jumps B)) {f : Cn n → V}
    (hf : IsSection (fun y ↦ (F y).fil) z p.val f) (u : Cn n) :
    fderiv ℂ f z u - ∑ i, b.coord (a p i) (f z) •
      fderiv ℂ (fun y ↦ pivotFrame b a (F y) p i) z u ∈ (F z).fil p.val := by
  let c := fun i y ↦ b.coord (a p i) (f y)
  let v := fun i y ↦ pivotFrame b a (F y) p i
  have hc (i) : DifferentiableAt ℂ (c i) z :=
    (b.coord (a p i)).toContinuousLinearMap.differentiableAt.comp z hf.hol.differentiableAt
  have hv (i) : DifferentiableAt ℂ (v i) z := (pivotFrame_section hF h ha p i).hol.differentiableAt
  have he : f =ᶠ[𝓝 z] fun y ↦ ∑ i, c i y • v i y := by
    filter_upwards [eventually_pivot hF h ha, hf.mem] with y hy hfy
    have ht := transverse_zero hy.1 hy.2 p hfy
    rw [transverse_apply, sub_eq_zero] at ht
    exact ht
  rw [he.fderiv_eq, fderiv_fun_sum (A := fun i y ↦ c i y • v i y)
    (fun i _ ↦ (hc i).smul (hv i)), sum_apply, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [fderiv_fun_smul (hc i) (hv i), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  change c i z • fderiv ℂ (v i) z u + _ - c i z • fderiv ℂ (v i) z u ∈ _
  rw [add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (pivotFrame_section hF h ha p i).mem.self_of_nhds

/-- The infinitesimal section test, like separation of flags, only needs
strict positive-rank drops. Repeated and zero steps are handled as germs. -/
theorem invisible_of_jumps (h : ∀ᶠ y in 𝓝 z, F y ∈ B.hood) (u : Cn n)
    (hj : ∀ p : ↥(jumps B), ∀ f, IsSection (fun y ↦ (F y).fil) z p.val f →
      fderiv ℂ f z u ∈ (F z).fil p.val) : u ∈ invisible (fun y ↦ (F y).fil) z := by
  have hzero (p : ℤ) (hz : ∀ᶠ y in 𝓝 z, (F y).fil p = ⊥) (f : Cn n → V)
      (hf : IsSection (fun y ↦ (F y).fil) z p f) : fderiv ℂ f z u ∈ (F z).fil p := by
    have he : f =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hz, hf.mem] with y hy hm
      simpa only [hy, Submodule.mem_bot] using hm
    rw [he.fderiv_eq, fderiv_const_apply]
    exact Submodule.zero_mem _
  intro p
  change ∀ f, IsSection (fun y ↦ (F y).fil) z p f → fderiv ℂ f z u ∈ (F z).fil p
  by_cases hl : M.lo ≤ p
  · by_cases hh : p ≤ M.hi
    · induction p, hl using Int.leInduction with
      | base => intro f _; rw [(F z).pos.top]; exact Submodule.mem_top
      | succ p hp ih =>
        by_cases hz : 0 < finrank ℂ (B.fil (p+1))
        · by_cases hd : finrank ℂ (B.fil (p+1)) < finrank ℂ (B.fil p)
          · exact hj ⟨p+1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,hz,
              by rw [add_sub_cancel_right]; exact hd⟩⟩
          · have he : ∀ᶠ y in 𝓝 z, (F y).fil (p+1) = (F y).fil p := by
              filter_upwards [h] with y hy
              apply Submodule.eq_of_le_of_finrank_le ((F y).pos.anti (by omega))
              rw [rank_hood hy, rank_hood hy]
              exact le_of_not_gt hd
            intro f hf
            rw [he.self_of_nhds]
            exact ih (by omega) f ⟨hf.hol, (he.and hf.mem).mono fun _ hy ↦ hy.1 ▸ hy.2⟩
        · apply hzero
          filter_upwards [h] with y hy
          rw [← Submodule.finrank_eq_zero, rank_hood hy]
          exact Nat.eq_zero_of_not_pos hz
    · apply hzero
      exact Eventually.of_forall fun y ↦ bot_unique
        (((F y).pos.anti (show M.hi + 1 ≤ p by omega)).trans_eq (F y).pos.bot)
  · intro f _
    exact (F z).pos.anti (show p ≤ M.lo by omega) (by rw [(F z).pos.top]; exact Submodule.mem_top)

/-- The common kernel of the proper exchange differentials is exactly the
invisible subspace. No Higgs comparison, immersion or horizontality is assumed. -/
theorem invisible_iff_exchange (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (u : Cn n) :
    u ∈ invisible (fun y ↦ (F y).fil) z ↔ ∀ s : Exchange a,
      fderiv ℂ (fun y ↦ graphCoordinate b B (F y) s.index / graphCoordinate b B (F y) a) z u = 0 := by
  constructor
  · intro hu s
    have hm := hu _ _ (pivotFrame_section hF h ha s.1 s.2.1)
    have ht := transverse_zero h ha s.1 hm
    rw [transverse_fixed s.1 (fun j ↦ pivotFrame_derivative hF h ha s.1 s.2.1 j u)] at ht
    rw [exchange_derivative hF h ha, ht, map_zero]
  · intro hd
    apply invisible_of_jumps ((eventually_pivot hF h ha).mono fun _ hy ↦ hy.1)
    intro p f hf
    have hv (i) : fderiv ℂ (fun y ↦ pivotFrame b a (F y) p i) z u = 0 := by
      apply b.ext_elem
      intro k
      rw [← Basis.coord_apply, ← Basis.coord_apply, map_zero]
      by_cases hk : k ∈ Set.range (a p)
      · obtain ⟨j,rfl⟩ := hk
        exact pivotFrame_derivative hF h ha p i j u
      · have he := hd ⟨p,i,k,hk⟩
        rw [exchange_derivative hF h ha] at he
        exact he
    simpa only [hv, smul_zero, Finset.sum_const_zero, sub_zero] using
      section_derivative_mod hF h ha p hf u

/-- Full rank of a square tuple of exchange ratios detects immersion of the
actual flag at that very point. -/
theorem invisible_eq_bot_of_exchange (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (s : Fin n → Exchange a)
    (hs : Function.Surjective (fderiv ℂ (fun y i ↦
      graphCoordinate b B (F y) (s i).index / graphCoordinate b B (F y) a) z)) :
    invisible (fun y ↦ (F y).fil) z = ⊥ := by
  let g := fun y i ↦ graphCoordinate b B (F y) (s i).index / graphCoordinate b B (F y) a
  have hg : AnalyticAt ℂ g z := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact (((hol_graphCoordinate h b (s i).index).comp hF).div
      ((hol_graphCoordinate h b a).comp hF) ha).analyticAt
  have hi : Function.Injective (fderiv ℂ g z) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ g z).toLinearMap)).mpr hs
  apply bot_unique
  intro u hu
  rw [Submodule.mem_bot]
  apply hi
  rw [map_zero]
  funext i
  have he : fderiv ℂ (fun y ↦ g y i) z u = 0 := (invisible_iff_exchange hF h ha u).mp hu (s i)
  rw [fderiv_apply hg.differentiableAt i] at he
  exact he

/-- At an arbitrary chart point the jet of the normalized row is the
transverse component of the derivative of the graph centred at that point. -/
theorem pivotFrame_derivative_eq_graph (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (p : ↥(jumps B)) (i : Fin (stepRank B p.val))
    (u : Cn n) :
    fderiv ℂ (fun y ↦ pivotFrame b a (F y) p i) z u = transverse b a (F z) p
      (fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z u (pivotFrame b a (F z) p i)) := by
  let v := pivotFrame b a (F z) p i
  let g := fun y ↦ (F z).graph (F y) p.val
  let ev := ContinuousLinearMap.apply ℂ V v
  have hg : AnalyticAt ℂ g z := (analyticAt_pi_iff.mp
    (analyticAt_flag_chart hF (F z).mem_hood)) ⟨p.val,(Finset.mem_filter.mp p.property).1⟩
  have hs : IsSection (fun y ↦ (F y).fil) z p.val (ev ∘ g) :=
    ⟨(ev.analyticAt _).comp hg, Eventually.of_forall fun y ↦ (F z).graph_mem (F y) p.val v⟩
  have hv : (ev ∘ g) z = v := Flag.graph_eq (F z).mem_hood
    (pivotFrame_section hF h ha p i).mem.self_of_nhds
  have ht := section_derivative_mod hF h ha p hs u
  rw [hv, (ev.hasFDerivAt.comp z hg.differentiableAt.hasFDerivAt).fderiv] at ht
  have hδ := (pivotFrame_basis h ha p).choose_spec.2
  simp only [v, hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at ht
  have he := transverse_zero h ha p ht
  rw [map_sub, sub_eq_zero,
    transverse_fixed p (fun j ↦ pivotFrame_derivative hF h ha p i j u)] at he
  exact he.symm

variable {Z : Scheme.{0}} {E N : ModSh.{0,0,0} Z.𝒪} {ω : E.Hom N} {x : Z.pt ℂ}
    {e : Basis (Fin n) (Z.Os x.support) (N x.support)} {k : ℕ}
    {c : Fin k → E x.support} {R : Fin k → V →ₗ[ℂ] V}

/-- The graph comparison gives an explicit formula in the supplied Higgs
columns for every exchange differential. No first-jet comparison between a
second determinant system and this analytic period map is assumed or asserted. -/
theorem exchange_derivative_eq_readForm (hF : HolAt F z) (h : F z ∈ B.hood)
    (ha : graphCoordinate b B (F z) a ≠ 0) (hg : GraphFormula F z x ω e c R)
    (s : Exchange a) (u : Cn n) :
    fderiv ℂ (fun y ↦ graphCoordinate b B (F y) s.index / graphCoordinate b B (F y) a) z u =
      ∑ l, readForm (N := N) x e (ω x.support (c l)) u *
        b.coord s.2.2.val (transverse b a (F z) s.1 (R l (pivotFrame b a (F z) s.1 s.2.1))) := by
  let p := s.1
  let v := pivotFrame b a (F z) p s.2.1
  let g := fun y ↦ (F z).graph (F y) p.val
  have hv : v ∈ (F z).fil p.val := (pivotFrame_section hF h ha p s.2.1).mem.self_of_nhds
  have hm : fderiv ℂ g z u v - ∑ l, readForm (N := N) x e (ω x.support (c l)) u • R l v ∈
      (F z).fil p.val := by
    have ht := ((F z).fil p.val).sum_mem (t := Finset.univ) (fun j _ ↦
      Submodule.smul_mem _ (u j) (hg j p.val v hv))
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul] at ht
    have he : ∑ j, u j • fderiv ℂ g z (Pi.basisFun ℂ (Fin n) j) v = fderiv ℂ g z u v := by
      conv => rhs; rw [← (Pi.basisFun ℂ (Fin n)).sum_repr u, map_sum, sum_apply]
      simp
    rw [he, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)] at ht
    simp only [readForm, Finset.sum_smul]
    simpa only [mul_comm] using ht
  have he := transverse_zero h ha p hm
  rw [map_sub, sub_eq_zero] at he
  rw [exchange_derivative hF h ha, pivotFrame_derivative_eq_graph hF h ha, he]
  simp only [map_sum, map_smul, smul_eq_mul, p, v]

end PivotFrame

variable {X : Type} [TopologicalSpace X] [Plots X] {G : Type} [Group G]
    [MulAction G (Flag M)]

/-- A local representative of `period` based at `B`. Only the restriction to
`W` has meaning. Bases, coordinates and all rank assertions are derived, not
fields of this structure. The marking of the ambient vector space is free. -/
structure PeriodData (period : X → Quotient (MulAction.orbitRel G (Flag M)))
    (x : X) (B : Flag M) where
  W : Set X
  opened : IsOpen W
  mem : x ∈ W
  flag : X → Flag M
  center : flag x = B
  hol : ∀ y ∈ W, HolAt flag y
  hood : ∀ y ∈ W, flag y ∈ B.hood
  represent : ∀ y ∈ W, Quotient.mk _ (flag y) = period y

section AllSteps

/-- A single ordered minor, indexed by *any* recorded step. Unlike `System.Index`,
this list is a disjoint union, not a product over strict jumps. -/
abbrev StepIndex (B : Flag M) (m : ℕ) := Σ p : ↥M.steps, Fin (stepRank B p.val) → Fin m

abbrev StepPivots (B : Flag M) (m : ℕ) := ∀ p : ↥M.steps, Fin (stepRank B p.val) → Fin m

def jumpStep (p : ↥(jumps B)) : ↥M.steps := ⟨p.val, (Finset.mem_filter.mp p.property).1⟩

def jumpPivots (a : StepPivots B m) : System.Index B m := fun p ↦ a (jumpStep p)

/-- These values are *defined* by minors of moving vectors in `V`, not as ratios. -/
def stepValues (b : Basis (Fin m) ℂ V) (a : StepPivots B m) (Q : Flag M) (k : StepIndex B m) : ℂ :=
  minor b (stepFrame b B Q k.1.val (a k.1)) k.2

variable {b : Basis (Fin m) ℂ V} {a : StepPivots B m}

/-- Restrict to the jumps and take the Segre product. This recovers exactly
the normalized coordinates with the indexing used by `System.sectionAt`. -/
theorem prod_stepValues (ha : ∀ p : ↥M.steps, minor b (graphFrame B Q p.val) (a p) ≠ 0)
    (k : System.Index B m) :
    (∏ p, stepValues b a Q ⟨jumpStep p, k p⟩) =
      graphCoordinate b B Q k / graphCoordinate b B Q (jumpPivots a) := by
  exact pivotFrame_eval (a := jumpPivots a) (b := b) (Q := Q)
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ha (jumpStep p)) k

/-- An incidence test on the actual subspace. Only the pivot and proper exchanges
occur. The equations are homogeneous, separately at each step. -/
def Incident {n : ℕ} (b : Basis (Fin m) ℂ V) (W : Submodule ℂ V) (u : Fin n → Fin m)
    (t : (Fin n → Fin m) → ℂ) : Prop :=
  t u ≠ 0 ∧ ∀ k ∉ Set.range u, t u • W.dualRestrict (b.coord k) =
    ∑ i, t (Function.update u i k) • W.dualRestrict (b.coord (u i))

/-- Taking coordinates of the restricted covectors proves the precise content
of incidence on this chart. No equation is asserted for any higher exchange. -/
theorem incident_iff (h : Q ∈ B.hood) {p : ℤ} {u : Fin (stepRank B p) → Fin m}
    (hu : minor b (graphFrame B Q p) u ≠ 0) (t : (Fin (stepRank B p) → Fin m) → ℂ) :
    Incident b (Q.fil p) u t ↔ t u ≠ 0 ∧ ∀ k ∉ Set.range u, ∀ i,
      t (Function.update u i k) / t u =
        minor b (graphFrame B Q p) (Function.update u i k) / minor b (graphFrame B Q p) u := by
  obtain ⟨e,he,hc⟩ := flag_dual_basis h p b hu
  unfold Incident
  apply and_congr_right
  intro ht
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
  have hr : (∑ i, t (Function.update u i k) • (Q.fil p).dualRestrict (b.coord (u i))) =
      e.equivFun.symm (fun i ↦ t (Function.update u i k)) := by
    simp only [Basis.equivFun_symm_apply, he]
  rw [hr, ← e.equivFun.injective.eq_iff, LinearEquiv.apply_symm_apply, funext_iff]
  refine forall_congr' fun i ↦ ?_
  change e.coord i (t u • (Q.fil p).dualRestrict (b.coord k)) = _ ↔ _
  rw [map_smul, smul_eq_mul, hc, div_eq_iff ht, mul_comm (t u), eq_comm]

/-- The normalized local minors satisfy the incidence equations themselves. -/
theorem stepValues_incident (h : Q ∈ B.hood) (p : ↥M.steps)
    (hp : minor b (graphFrame B Q p.val) (a p) ≠ 0) :
    Incident b (Q.fil p.val) (a p) (fun k ↦ stepValues b a Q ⟨p,k⟩) := by
  rw [incident_iff h hp]
  simp only [stepValues, stepFrame_eval hp, div_self hp, div_one]
  exact ⟨one_ne_zero,fun _ _ _ ↦ trivial⟩

/-- Compare just the incident entries. Proportionality may use an independent
scalar at every jump. Unused minors may even be arbitrary. -/
theorem flag_eq_of_incident {R : Flag M} (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    (ha : ∀ p : ↥M.steps, minor b (graphFrame B Q p.val) (a p) ≠ 0)
    (ha' : ∀ p : ↥M.steps, minor b (graphFrame B R p.val) (a p) ≠ 0)
    {t t' : StepIndex B m → ℂ}
    (ht : ∀ p : ↥(jumps B), Incident b (Q.fil p.val) (a (jumpStep p))
      (fun k ↦ t ⟨jumpStep p,k⟩))
    (ht' : ∀ p : ↥(jumps B), Incident b (R.fil p.val) (a (jumpStep p))
      (fun k ↦ t' ⟨jumpStep p,k⟩))
    (he : ∀ p : ↥(jumps B), let q := jumpStep p
      ∃ c : ℂ, c ≠ 0 ∧ t ⟨q,a q⟩ = c * t' ⟨q,a q⟩ ∧ ∀ k ∉ Set.range (a q), ∀ i,
        t ⟨q,Function.update (a q) i k⟩ = c * t' ⟨q,Function.update (a q) i k⟩) : Q = R := by
  apply ext_jumps hq hr
  intro p hp
  let r : ↥(jumps B) := ⟨p,hp⟩
  let q := jumpStep r
  obtain ⟨c,hc,h0,h1⟩ := he r
  have hx := ((incident_iff hq (ha q) _).mp (ht r)).2
  have hy := ((incident_iff hr (ha' q) _).mp (ht' r)).2
  have hs (i) (k) (hk : k ∉ Set.range (a q)) :=
    (hx k hk i).symm.trans ((show t ⟨q,Function.update (a q) i k⟩ / t ⟨q,a q⟩ =
      t' ⟨q,Function.update (a q) i k⟩ / t' ⟨q,a q⟩ by
        rw [h1 k hk i,h0,mul_div_mul_left _ _ hc]).trans (hy k hk i))
  rw [← (graphFrame_basis hq p).2, ← (graphFrame_basis hr p).2]
  apply span_eq_of_minors (div_ne_zero (ha q) (ha' q)) (ha q)
  intro k
  rw [div_mul_eq_mul_div, eq_div_iff (ha' q), mul_comm (minor b (graphFrame B Q q.val) (a q))]
  exact (div_eq_div_iff (ha q) (ha' q)).mp (minor_ratio_eq_of_exchange b (ha q) (ha' q) hs k)

end AllSteps

namespace PeriodData
variable {period : X → Quotient (MulAction.orbitRel G (Flag M))} {x y z : X}
    (D : PeriodData period x B)

/-- Local basis in the fixed ambient space for every filtration step. -/
def frame (y : X) (p : ℤ) : Fin (stepRank B p) → V := graphFrame B (D.flag y) p

theorem independent (hy : y ∈ D.W) (p : ℤ) : LinearIndependent ℂ (D.frame y p) :=
  (graphFrame_basis (D.hood y hy) p).1

theorem spans (hy : y ∈ D.W) (p : ℤ) :
    Submodule.span ℂ (Set.range (D.frame y p)) = (D.flag y).fil p :=
  (graphFrame_basis (D.hood y hy) p).2

theorem hol_entry (hy : y ∈ D.W) {p : ℤ} (hp : p ∈ M.steps)
    (i : Fin (stepRank B p)) (l : V →ₗ[ℂ] ℂ) : HolAt (fun z => l (D.frame z p i)) y :=
  (hol_graph_entry (D.hood y hy) hp i l).comp (D.hol y hy)

def coordinate (b : Basis (Fin m) ℂ V) (y : X) : System.Index B m → ℂ :=
  graphCoordinate b B (D.flag y)

theorem hol_coordinate (b : Basis (Fin m) ℂ V) (hy : y ∈ D.W) (a : System.Index B m) :
    HolAt (fun z => D.coordinate b z a) y :=
  (hol_graphCoordinate (D.hood y hy) b a).comp (D.hol y hy)

theorem exists_ne (b : Basis (Fin m) ℂ V) (hy : y ∈ D.W) :
    ∃ a, D.coordinate b y a ≠ 0 := exists_graphCoordinate_ne (D.hood y hy) b

theorem flag_eq_of_projectively_equal (hy : y ∈ D.W) (hz : z ∈ D.W)
    {b : Basis (Fin m) ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ a, D.coordinate b y a = c * D.coordinate b z a) : D.flag y = D.flag z :=
  flag_eq_of_graphCoordinate (D.hood y hy) (D.hood z hz) hc h

theorem period_eq_of_projectively_equal (hy : y ∈ D.W) (hz : z ∈ D.W)
    {b : Basis (Fin m) ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ a, D.coordinate b y a = c * D.coordinate b z a) : period y = period z := by
  rw [← D.represent y hy, ← D.represent z hz, D.flag_eq_of_projectively_equal hy hz hc h]

/-- One common affine Plücker chart around the selected point. -/
theorem exists_pivot (b : Basis (Fin m) ℂ V) :
    ∃ (U : Set X) (a : System.Index B m), IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      ∀ y ∈ U, D.coordinate b y a ≠ 0 ∧
        ∀ j, HolAt (fun z => D.coordinate b z j / D.coordinate b z a) y := by
  obtain ⟨a,ha⟩ := D.exists_ne b D.mem
  have hn := (D.hol_coordinate b D.mem a).continuousAt.eventually_ne ha
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp (inter_mem (D.opened.mem_nhds D.mem) hn)
  refine ⟨U,a,ho,hx,fun _ hy => (hs hy).1,?_⟩
  intro y hy
  have hw := (hs hy).1
  exact ⟨(hs hy).2,fun j => (D.hol_coordinate b hw j).div (D.hol_coordinate b hw a) (hs hy).2⟩

/-- One local chart trivializes the dual of each moving flag step at the
recorded jumps. The trivializing covectors are restrictions of a fixed list
of ambient coordinates, and all other columns in those bases are holomorphic. -/
theorem exists_dual_chart (b : Basis (Fin m) ℂ V) :
    ∃ (U : Set X) (a : System.Index B m), IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      (∀ y ∈ U, D.coordinate b y a ≠ 0) ∧
      ∀ p : ↥(jumps B), ∃ c : X → Fin (stepRank B p.val) → Fin m → ℂ,
        (∀ y ∈ U, ∀ i k, HolAt (fun z ↦ c z i k) y) ∧
        ∀ y ∈ U, ∃ e : Basis (Fin (stepRank B p.val)) ℂ (Dual ℂ ((D.flag y).fil p.val)),
          (∀ i, e i = ((D.flag y).fil p.val).dualRestrict (b.coord (a p i))) ∧
          ∀ i k, c y i k = e.coord i (((D.flag y).fil p.val).dualRestrict (b.coord k)) := by
  obtain ⟨U,a,ho,hx,hs,hp⟩ := D.exists_pivot b
  refine ⟨U,a,ho,hx,hs,fun y hy ↦ (hp y hy).1,?_⟩
  intro p
  have hn (y) (hy : y ∈ U) : minor b (D.frame y p.val) (a p) ≠ 0 := by
    have hg : ∏ q : ↥(jumps B), minor b (D.frame y q.val) (a q) ≠ 0 := (hp y hy).1
    exact Finset.prod_ne_zero_iff.mp hg p (Finset.mem_univ _)
  refine ⟨fun y i k ↦ minor b (D.frame y p.val) (Function.update (a p) i k) /
    minor b (D.frame y p.val) (a p),?_,?_⟩
  · intro y hy i k
    have hminor (j) : HolAt (fun z ↦ minor b (D.frame z p.val) j) y :=
      (hol_graph_minor (D.hood y (hs hy)) (Finset.mem_filter.mp p.property).1 b j).comp
        (D.hol y (hs hy))
    exact (hminor _).div (hminor _) (hn y hy)
  · intro y hy
    obtain ⟨e,he,hc⟩ := flag_dual_basis (D.hood y (hs hy)) p.val b (hn y hy)
    exact ⟨e,he,fun i k ↦ (hc i k).symm⟩

/-- Choose a pivot at every step, and a single open set on which all work.
No assumption of constant rank outside the original graph chart is involved. -/
theorem exists_step_chart (b : Basis (Fin m) ℂ V) :
    ∃ (U : Set X) (a : StepPivots B m), IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      ∀ y ∈ U, ∀ p : ↥M.steps, minor b (D.frame y p.val) (a p) ≠ 0 := by
  choose a ha using fun p : ↥M.steps ↦ exists_minor b (D.independent D.mem p.val)
  have hn : ∀ᶠ y in 𝓝 x, ∀ p : ↥M.steps, minor b (D.frame y p.val) (a p) ≠ 0 := by
    apply eventually_all.mpr
    intro p
    exact ((hol_graph_minor (D.hood x D.mem) p.property b (a p)).comp
      (D.hol x D.mem)).continuousAt.eventually_ne (ha p)
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp ((D.opened.eventually_mem D.mem).and hn)
  exact ⟨U,a,ho,hx,fun _ hy ↦ (hs hy).1,fun _ hy ↦ (hs hy).2⟩

end PeriodData

section Comparison
variable {Z : Scheme.{0}}

omit [FiniteDimensional ℂ V] in
/-- A change of generators scales every maximal minor by the same determinant,
even if the new rows are dependent. This works for arbitrary subspaces,
including the corrected steps at a puncture. -/
theorem minors_from_rows {d : ℕ} (b : Basis (Fin m) ℂ V) {v w : Fin d → V}
    (hv : ∀ i, v i ∈ Submodule.span ℂ (Set.range w)) :
    ∃ C : Matrix (Fin d) (Fin d) ℂ, (∀ i, ∑ k, C i k • w k = v i) ∧
      ∀ j, minor b v j = C.det * minor b w j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ
    (v := w) (x := v i)).mp (hv i)
  refine ⟨Matrix.of c,hc,fun j => ?_⟩
  unfold minor
  rw [← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i k
  rw [Matrix.of_apply, ← hc i, map_sum, Matrix.mul_apply]
  simp only [map_smul, smul_eq_mul, Matrix.of_apply]

/-- Projective evaluation in a graph chart is equivalent to spanning the actual
steps. The rows need not be normalized, and their independence is not an input.
The reverse expansion, in the given rows, proves that the common factor is a
unit even before any pivot is selected. -/
theorem frameProduct_eval_iff_span (h : Q ∈ B.hood) (b : Basis (Fin m) ℂ V)
    (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V) :
    (∃ c : ℂ, c ≠ 0 ∧ ∀ j, frameProduct b v j = c * graphCoordinate b B Q j) ↔
      ∀ p, Submodule.span ℂ (Set.range (v p)) = Q.fil p.val := by
  obtain ⟨a,ha⟩ := exists_graphCoordinate_ne h b
  constructor
  · rintro ⟨c,hc,he⟩ p
    have hv : frameProduct b v a ≠ 0 := by rw [he]; exact mul_ne_zero hc ha
    obtain ⟨hn,d,hd,hk⟩ := projective_factor (κ := fun p : ↥(jumps B) ↦
      Fin (stepRank B p.val) → Fin m) (fun p ↦ minor b (v p))
      (fun p ↦ minor b (graphFrame B Q p.val)) a hv hc he p
    exact (span_eq_of_minors hd hn hk).trans (graphFrame_basis h p.val).2
  · intro hs
    have hm (p : ↥(jumps B)) (i) :
        graphFrame B Q p.val i ∈ Submodule.span ℂ (Set.range (v p)) := by
      rw [hs p, ← (graphFrame_basis h p.val).2]
      exact Submodule.subset_span (Set.mem_range_self _)
    choose C _ hC using fun p ↦ minors_from_rows b (hm p)
    have he (j : System.Index B m) : graphCoordinate b B Q j =
        (∏ p, (C p).det) * frameProduct b v j := by
      unfold graphCoordinate frameProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ hC p (j p)
    rw [he a] at ha
    have hc := (mul_ne_zero_iff.mp ha).1
    exact ⟨_,inv_ne_zero hc,fun j ↦ by rw [he j,inv_mul_cancel_left₀ hc]⟩

/-- A pivot for the graph works for *every* list of spanning rows, and one
normalization removes all changes of volume at all the jumps. -/
theorem frameProduct_ratios_of_span (h : Q ∈ B.hood) {b : Basis (Fin m) ℂ V}
    {v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V}
    (hs : ∀ p, Submodule.span ℂ (Set.range (v p)) = Q.fil p.val)
    {a : System.Index B m} (ha : graphCoordinate b B Q a ≠ 0) :
    frameProduct b v a ≠ 0 ∧ ∀ j, frameProduct b v j / frameProduct b v a =
      graphCoordinate b B Q j / graphCoordinate b B Q a := by
  obtain ⟨c,hc,he⟩ := (frameProduct_eval_iff_span h b v).mpr hs
  refine ⟨by rw [he]; exact mul_ne_zero hc ha,fun j ↦ ?_⟩
  rw [he j,he a,mul_div_mul_left _ _ hc]

/-- Expand the given rows in the moving basis once, before selecting any
columns. Thus the change-of-frame determinant is independent of the minor.
No independence of the given rows is needed. -/
theorem minors_in_graph (h : Q ∈ B.hood) {p : ℤ} (b : Basis (Fin m) ℂ V)
    {v : Fin (stepRank B p) → V} (hv : ∀ i, v i ∈ Q.fil p) :
    ∃ C : Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ,
      (∀ i, ∑ k, C i k • graphFrame B Q p k = v i) ∧
      ∀ j, minor b v j = C.det * minor b (graphFrame B Q p) j := by
  apply minors_from_rows
  rw [(graphFrame_basis h p).2]
  exact hv

/-- Evaluation of a determinant block factors through the analytic minors.
The scalar includes both the volume unit and the change of basis. -/
theorem Block.eval_graph {p : ℤ} (A : Block Z (stepRank B p) m)
    {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ} (h : Q ∈ B.hood)
    (hr : A.LiesIn b t (Q.fil p)) :
    ∃ d : ℂ, ∀ j, t.eval (A.detSection j) = d * minor b (graphFrame B Q p) j := by
  obtain ⟨e,he⟩ := hr
  obtain ⟨u,_,hu⟩ := A.eval_det b t e
  obtain ⟨C,_,hC⟩ := minors_in_graph h b he
  exact ⟨u * C.det,fun j => by rw [hu, hC, mul_assoc]⟩

/-- Product comparison at a point, including the base locus (`d = 0`).
This does not assert that the pointwise scalar is holomorphic. -/
theorem System.eval_graph (S : System Z B m) {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ}
    (h : Q ∈ B.hood) (hr : ∀ p, (S.block p).LiesIn b t (Q.fil p.val)) :
    ∃ d : ℂ, ∀ a, t.eval (S.sectionAt a) = d * graphCoordinate b B Q a := by
  choose d hd using fun p => (S.block p).eval_graph h (hr p)
  refine ⟨∏ p, d p,fun a => ?_⟩
  rw [sectionAt, map_prod, graphCoordinate, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => hd p (a p)

/-- A single nonvanishing evaluated coordinate forces a nonzero comparison
factor and identifies every normalized coordinate exactly. -/
theorem System.eval_graph_ratios (S : System Z B m) {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ}
    (h : Q ∈ B.hood) (hr : ∀ p, (S.block p).LiesIn b t (Q.fil p.val))
    {a} (ha : t.eval (S.sectionAt a) ≠ 0) :
    graphCoordinate b B Q a ≠ 0 ∧ ∀ k, t.eval (S.sectionAt k) / t.eval (S.sectionAt a) =
      graphCoordinate b B Q k / graphCoordinate b B Q a := by
  obtain ⟨d,hd⟩ := S.eval_graph h hr
  rw [hd] at ha
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
  exact ⟨h₂,fun k => by rw [hd, hd, mul_div_mul_left _ _ h₁]⟩

/-- On a complex point, a nonzero evaluated maximal minor already gives
an actual stalk basis. This is stronger than independence over the residue field. -/
theorem Block.generates_iff_exists_ne {n : ℕ} (A : Block Z n m) (t : Z.pt ℂ) :
    A.Generates t.support ↔ ∃ j, t.eval (A.detSection j) ≠ 0 := by
  refine ⟨A.exists_ne, ?_⟩
  rintro ⟨j,hj⟩
  rw [Scheme.pt.eval_def, ← isUnit_iff_ne_zero, isUnit_map_iff] at hj
  obtain ⟨e,he⟩ := (A.rank.isUnit_volume_iff _).mp hj
  unfold Generates
  apply top_unique
  rw [← e.span_eq, he]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨j i,rfl⟩

/-- Nonzero projective agreement of all minors recovers the moving subspace,
not merely its rank. The basis here is arbitrary. -/
theorem Block.liesIn_of_eval_graph {p : ℤ} (A : Block Z (stepRank B p) m)
    {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ} (h : Q ∈ B.hood)
    {a} (hne : t.eval (A.detSection a) ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ j, t.eval (A.detSection j) = c * minor b (graphFrame B Q p) j) :
    A.LiesIn b t (Q.fil p) := by
  obtain ⟨e⟩ := A.rank.exists_os_basis t.support
  obtain ⟨u,hu,hue⟩ := A.eval_det b t e
  rw [hue] at hne
  have hs := span_eq_of_minors (w := graphFrame B Q p) (div_ne_zero hc hu)
    (mul_ne_zero_iff.mp hne).2 (fun j => by
      rw [div_mul_eq_mul_div, eq_div_iff hu, mul_comm, ← hue, he])
  rw [(graphFrame_basis h p).2] at hs
  exact ⟨e, fun i => hs ▸ Submodule.subset_span (Set.mem_range_self i)⟩

/-- Exact obstruction to nonzero projective comparison at one point. In the
reverse direction each factor is recovered from the Segre product, so the
row condition cannot in general be dropped for a prescribed algebraic system. -/
theorem System.eval_graph_iff (S : System Z B m) (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    (h : Q ∈ B.hood) :
    (∃ d : ℂ, d ≠ 0 ∧ ∀ a, t.eval (S.sectionAt a) = d * graphCoordinate b B Q a) ↔
      ∀ p, (S.block p).Generates t.support ∧ (S.block p).LiesIn b t (Q.fil p.val) := by
  constructor
  · rintro ⟨d,hd,he⟩ p
    obtain ⟨a,ha⟩ := exists_graphCoordinate_ne h b
    have hn : t.eval (S.sectionAt a) ≠ 0 := by rw [he]; exact mul_ne_zero hd ha
    simp only [sectionAt, map_prod, graphCoordinate] at hn he
    obtain ⟨hne,c,hc,hc'⟩ := projective_factor (κ := fun p : ↥(jumps B) =>
      Fin (stepRank B p.val) → Fin m) (fun p j => t.eval ((S.block p).detSection j))
      (fun p => minor b (graphFrame B Q p.val)) a hn hd he p
    refine ⟨((S.block p).generates_iff_exists_ne t).mpr ⟨a p,hne⟩, ?_⟩
    exact (S.block p).liesIn_of_eval_graph h hne hc hc'
  · intro hp
    obtain ⟨d,he⟩ := S.eval_graph h (fun p => (hp p).2)
    obtain ⟨a,ha⟩ := S.exists_ne (x := t) (fun p => (hp p).1)
    rw [he] at ha
    exact ⟨d,(mul_ne_zero_iff.mp ha).1,he⟩

namespace Block
open scoped TensorProduct
variable {n : ℕ} (A : Block Z n m)

/-- The actual complex fibre, with scalar action given by evaluation at `t`. -/
abbrev fiber (t : Z.pt ℂ) :=
  letI := t.evalOs.toAlgebra
  ℂ ⊗[Z.Os t.support] A.N t.support

def fiberCol (t : Z.pt ℂ) (k : Fin m) : A.fiber t :=
  letI := t.evalOs.toAlgebra
  1 ⊗ₜ[Z.Os t.support] ModSh.lineCoeff (A.col k) t.support

/-- The nonzero pivot columns lift to a basis at the stalk. Reducing that
basis gives an actual complex basis with exactly the specified columns. -/
theorem exists_pivot_basis (t : Z.pt ℂ) {a : Fin n → Fin m} (ha : t.eval (A.detSection a) ≠ 0) :
    ∃ e : Basis (Fin n) (Z.Os t.support) (A.N t.support),
      ⇑e = fun i ↦ ModSh.lineCoeff (A.col (a i)) t.support := by
  rw [Scheme.pt.eval_def, ← isUnit_iff_ne_zero, isUnit_map_iff] at ha
  exact (A.rank.isUnit_volume_iff _).mp ha

/-- Coordinates in the pivot basis of the **fibre**, extended by zero where
this basis is unavailable. The value off the affine chart is immaterial. -/
def fiberCoord (t : Z.pt ℂ) (a : Fin n → Fin m) (i : Fin n) (k : Fin m) : ℂ :=
  letI := t.evalOs.toAlgebra
  if h : t.eval (A.detSection a) ≠ 0 then
    ((A.exists_pivot_basis t h).choose.baseChange ℂ).coord i (A.fiberCol t k)
  else 0

theorem fiberCoord_basis (t : Z.pt ℂ) {a : Fin n → Fin m} (ha : t.eval (A.detSection a) ≠ 0) :
    ∃ e : Basis (Fin n) ℂ (A.fiber t), (∀ i, e i = A.fiberCol t (a i)) ∧
      ∀ i k, A.fiberCoord t a i k = e.coord i (A.fiberCol t k) := by
  let := t.evalOs.toAlgebra
  let e := (A.exists_pivot_basis t ha).choose
  refine ⟨e.baseChange ℂ,?_,?_⟩
  · intro i
    rw [Basis.baseChange_apply, show ⇑e = _ from (A.exists_pivot_basis t ha).choose_spec]
    rfl
  · intro i k
    simp only [fiberCoord, dite_eq_left ha, e]

/-- One-column determinant ratios read off the actual complex column in
its pivot basis. No frame compatibility with a period map is assumed. -/
theorem eval_exchange (t : Z.pt ℂ) {a : Fin n → Fin m} (ha : t.eval (A.detSection a) ≠ 0)
    (i : Fin n) (k : Fin m) :
    t.eval (A.detSection (Function.update a i k)) / t.eval (A.detSection a) =
      A.fiberCoord t a i k := by
  let := t.evalOs.toAlgebra
  let e := (A.exists_pivot_basis t ha).choose
  let c := fun j ↦ ModSh.lineCoeff (A.col j) t.support
  have he : ⇑e = c ∘ a := (A.exists_pivot_basis t ha).choose_spec
  have hdet : e.det (c ∘ Function.update a i k) = e.repr (c k) i := by
    rw [Function.comp_update, ← he, Basis.det_apply, Basis.toMatrix_update,
      Basis.toMatrix_self, ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  have hnum : A.detSection (Function.update a i k) t.support =
      A.detSection a t.support * e.repr (c k) i := by
    change A.rank.volume _ (c ∘ Function.update a i k) = A.rank.volume _ (c ∘ a) * _
    rw [A.rank.volume_basis e, hdet, ← he]
  apply (div_eq_iff ha).mpr
  simp only [fiberCoord, dite_eq_left ha, Basis.coord_apply, fiberCol, Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  rw [Scheme.pt.eval_def, hnum, map_mul, mul_comm]
  rfl

/-- Send each marked coordinate to the reduction of the corresponding column.
The kernel is a subspace of the *fixed* ambient dual; no stalk basis occurs. -/
def specialize (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ) : Dual ℂ V →ₗ[ℂ] A.fiber t :=
  b.dualBasis.constr ℂ (A.fiberCol t)

omit [FiniteDimensional ℂ V] in
theorem specialize_coord (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ) (k : Fin m) :
    A.specialize b t (b.coord k) = A.fiberCol t k := by
  rw [specialize, ← b.coe_dualBasis, Basis.constr_basis]

omit [FiniteDimensional ℂ V] in
/-- Computing the kernel in *any* stalk basis gives the annihilator of its
rows. In particular the row space is independent of that basis. -/
theorem ker_specialize (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    (e : Basis (Fin n) (Z.Os t.support) (A.N t.support)) :
    (A.specialize b t).ker = (Submodule.span ℂ (Set.range (A.rows b t e))).dualAnnihilator := by
  let := t.evalOs.toAlgebra
  ext l
  have entry (i : Fin n) :
      (e.baseChange ℂ).coord i (A.specialize b t l) = l (A.rows b t e i) := by
    rw [specialize, Basis.constr_apply_fintype, map_sum, ← b.sum_repr (A.rows b t e i), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, Basis.equivFun_apply, Basis.dualBasis_repr,
      ← b.coord_apply, rows, b.coord_equivFun_symm, fiberCol, Basis.coord_apply,
      Basis.baseChange_repr_tmul, smul_eq_mul, smul_eq_mul, Algebra.smul_def, mul_one, mul_comm]
    rfl
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h w hw
    have hle : Submodule.span ℂ (Set.range (A.rows b t e)) ≤ l.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change l (A.rows b t e i) = 0
      rw [← entry i, h, map_zero]
    exact hle hw
  · intro h
    apply (e.baseChange ℂ).ext_elem
    intro i
    rw [← Basis.coord_apply, entry, map_zero, Finsupp.zero_apply]
    exact h _ (Submodule.subset_span (Set.mem_range_self i))

/-- In matching ranks a one-sided test on column relations already forces
both generation over the local ring and the correct moving subspace. -/
theorem ker_le_iff (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    {W : Submodule ℂ V} (hd : finrank ℂ W = n) :
    (A.specialize b t).ker ≤ W.dualAnnihilator ↔ A.Generates t.support ∧ A.LiesIn b t W := by
  constructor
  · intro hk
    obtain ⟨e⟩ := A.rank.exists_os_basis t.support
    rw [A.ker_specialize b t e] at hk
    have hs := Submodule.dualCoannihilator_anti hk
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
      Subspace.dualAnnihilator_dualCoannihilator_eq] at hs
    have he := Submodule.eq_of_le_of_finrank_le hs (by
      exact (finrank_range_le_card (R := ℂ) (A.rows b t e)).trans
        ((Fintype.card_fin n).trans hd.symm).le)
    have hi : LinearIndependent ℂ (A.rows b t e) := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact ((Fintype.card_fin n).trans hd.symm).trans
        (congrArg (fun S : Submodule ℂ V ↦ finrank ℂ S) he)
    obtain ⟨a,ha⟩ := exists_minor b hi
    obtain ⟨c,hc,heval⟩ := A.eval_det b t e
    refine ⟨(A.generates_iff_exists_ne t).mpr ⟨a,?_⟩,e,fun i ↦ ?_⟩
    · rw [heval]; exact mul_ne_zero hc ha
    · rw [he]; exact Submodule.subset_span (Set.mem_range_self i)
  · rintro ⟨hg,e,hr⟩
    obtain ⟨a,ha⟩ := A.exists_ne (x := t) hg
    obtain ⟨c,_,he⟩ := A.eval_det b t e
    rw [he] at ha
    rw [A.ker_specialize b t e, A.span_rows hr hd.le (mul_ne_zero_iff.mp ha).2]

omit [FiniteDimensional ℂ V] in
/-- A reading of the actual fibre need not be assumed invertible. It is enough
that it takes each reduced column to the corresponding restricted coordinate. -/
theorem ker_le_of_reading {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ} {W : Submodule ℂ V}
    (r : A.fiber t →ₗ[ℂ] Dual ℂ W) (hr : ∀ k, r (A.fiberCol t k) = W.dualRestrict (b.coord k)) :
    (A.specialize b t).ker ≤ W.dualAnnihilator := by
  have h : r.comp (A.specialize b t) = W.dualRestrict := by
    apply b.dualBasis.ext
    intro k
    rw [Basis.coe_dualBasis, LinearMap.comp_apply, specialize_coord, hr]
  change (A.specialize b t).ker ≤ W.dualRestrict.ker
  rw [← h]
  exact LinearMap.ker_le_ker_comp _ _

/-- The relation test constructs a unique isomorphism with the dual of the
actual flag step. The comparison is defined by factoring restriction through
specialization, not by choosing any compatible local trivializations. -/
theorem existsUnique_reading {b : Basis (Fin m) ℂ V} {t : Z.pt ℂ} {W : Submodule ℂ V}
    (hd : finrank ℂ W = n) (hk : (A.specialize b t).ker ≤ W.dualAnnihilator) :
    ∃! r : A.fiber t ≃ₗ[ℂ] Dual ℂ W, ∀ k, r (A.fiberCol t k) = W.dualRestrict (b.coord k) := by
  let := t.evalOs.toAlgebra
  obtain ⟨e⟩ := A.rank.exists_os_basis t.support
  let := Module.Finite.of_basis (e.baseChange ℂ)
  let s := A.specialize b t
  have hd' : finrank ℂ (A.fiber t) = finrank ℂ (Dual ℂ W) := by
    rw [finrank_eq_card_basis (e.baseChange ℂ), Fintype.card_fin, Subspace.dual_finrank_eq, hd]
  have hrest : Function.Surjective W.dualRestrict :=
    LinearMap.dualMap_surjective_of_injective W.subtype_injective
  have hs : Function.Surjective s := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h₁ := s.finrank_range_add_finrank_ker
    have h₂ := W.dualRestrict.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hrest, finrank_top] at h₂
    have h₃ : finrank ℂ s.ker ≤ finrank ℂ W.dualRestrict.ker := Submodule.finrank_mono hk
    exact le_antisymm s.range.finrank_le (by rw [hd']; omega)
  let r := (s.ker.liftQ W.dualRestrict hk).comp (s.quotKerEquivOfSurjective hs).symm.toLinearMap
  have hr (l : Dual ℂ V) : r (s l) = W.dualRestrict l := by
    rw [show r (s l) = s.ker.liftQ W.dualRestrict hk ((s.quotKerEquivOfSurjective hs).symm
      (s l)) from rfl, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hr' : Function.Surjective r := by
    intro l
    obtain ⟨g,rfl⟩ := hrest l
    exact ⟨s g, hr g⟩
  let R := LinearEquiv.ofBijective r
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mpr hr',hr'⟩
  have hcol (k) : R (A.fiberCol t k) = W.dualRestrict (b.coord k) := by
    rw [← A.specialize_coord b t k]
    exact hr _
  refine ⟨R,hcol,?_⟩
  intro r' hcol'
  have he : r'.toLinearMap.comp s = R.toLinearMap.comp s := by
    apply b.dualBasis.ext
    intro k
    rw [Basis.coe_dualBasis]
    change r' (A.specialize b t (b.coord k)) = R (A.specialize b t (b.coord k))
    rw [specialize_coord, hcol', hcol]
  apply LinearEquiv.ext
  intro w
  obtain ⟨l,rfl⟩ := hs w
  exact LinearMap.congr_fun he l

end Block

/-- Intrinsic projective comparison. A relation among the actual reduced
columns of each block must vanish on its flag step. No condition on the
sizes of minors, on generation or on a choice of basis is added. -/
theorem System.eval_graph_iff_ker_le (S : System Z B m) (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    (h : Q ∈ B.hood) :
    (∃ d : ℂ, d ≠ 0 ∧ ∀ a, t.eval (S.sectionAt a) = d * graphCoordinate b B Q a) ↔
      ∀ p, ((S.block p).specialize b t).ker ≤ (Q.fil p.val).dualAnnihilator := by
  rw [S.eval_graph_iff b t h]
  exact forall_congr' fun p ↦ ((S.block p).ker_le_iff b t (stepRank_eq h p.val)).symm

section ExchangeComparison

omit [FiniteDimensional ℂ V] in
/-- The entire product ratio for one exchange is one scalar coordinate of
one column in one fibre. No other block has to be trivialized. -/
theorem System.eval_exchange (S : System Z B m) (t : Z.pt ℂ) {a : System.Index B m}
    (ha : t.eval (S.sectionAt a) ≠ 0) (s : Exchange a) :
    t.eval (S.sectionAt s.index) / t.eval (S.sectionAt a) =
      (S.block s.1).fiberCoord t (a s.1) s.2.1 s.2.2.val := by
  simp only [sectionAt, map_prod] at ha ⊢
  rw [exchange_ratio (fun p j ↦ t.eval ((S.block p).detSection j)) ha s]
  exact (S.block s.1).eval_exchange t (Finset.prod_ne_zero_iff.mp ha _ (Finset.mem_univ _)) _ _

omit [FiniteDimensional ℂ V] in
private theorem System.eval_frameProduct (S : System Z B m) (t : Z.pt ℂ) (b : Basis (Fin m) ℂ V) :
    ∃ (v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V) (u : ℂ), u ≠ 0 ∧
      ∀ k, t.eval (S.sectionAt k) = u * frameProduct b v k := by
  let e := fun p ↦ Classical.choice ((S.block p).rank.exists_os_basis t.support)
  choose d hd he using fun p ↦ (S.block p).eval_det b t (e p)
  refine ⟨fun p ↦ (S.block p).rows b t (e p),∏ p, d p,
    Finset.prod_ne_zero_iff.mpr (fun p _ ↦ hd p),?_⟩
  intro k
  simp only [sectionAt, map_prod, he, Finset.prod_mul_distrib, frameProduct]

/-- Exact test in a common chart. Only the nonpivot entries of the reduced
columns are compared. It is not necessary to assume any equality of all the
remaining determinants, nor freeness of the reduced columns separately. -/
theorem System.ker_le_iff_exchange (S : System Z B m) (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    (h : Q ∈ B.hood) {a : System.Index B m} (ha : t.eval (S.sectionAt a) ≠ 0)
    (hb : graphCoordinate b B Q a ≠ 0) :
    (∀ p, ((S.block p).specialize b t).ker ≤ (Q.fil p.val).dualAnnihilator) ↔
    ∀ s : Exchange a, (S.block s.1).fiberCoord t (a s.1) s.2.1 s.2.2.val =
      graphCoordinate b B Q s.index / graphCoordinate b B Q a := by
  rw [← S.eval_graph_iff_ker_le b t h]
  constructor
  · rintro ⟨d,hd,he⟩ s
    rw [← S.eval_exchange t ha s, he, he, mul_div_mul_left _ _ hd]
  · intro he
    obtain ⟨v,d,hd,hv⟩ := S.eval_frameProduct t b
    have hn : frameProduct b v a ≠ 0 := (mul_ne_zero_iff.mp ((hv a) ▸ ha)).2
    have hs (s : Exchange a) : frameProduct b v s.index / frameProduct b v a =
        graphCoordinate b B Q s.index / graphCoordinate b B Q a := by
      rw [← he s, ← S.eval_exchange t ha s, hv, hv, mul_div_mul_left _ _ hd]
    refine ⟨_,div_ne_zero ha hb,fun k ↦ ?_⟩
    have hk : t.eval (S.sectionAt k) / t.eval (S.sectionAt a) =
        graphCoordinate b B Q k / graphCoordinate b B Q a := by
      rw [hv, hv, mul_div_mul_left _ _ hd]
      exact frameProduct_ratio_eq (a := a) (b := b) (v := v)
        (w := fun p ↦ graphFrame B Q p.val) hn hb hs k
    rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm (t.eval (S.sectionAt a))]
    exact (div_eq_div_iff ha hb).mp hk

end ExchangeComparison

section FiberJet
open Asymptotics
variable {n : ℕ} {a : System.Index B m} (S : System Z B m)

/-- The selected coordinates in the bases of the reduced columns. Their
scalar values belong to a fixed space even as the actual fibres vary. -/
def System.fiberTuple (s : Fin n → Exchange a) (t : Z.pt ℂ) : Cn n :=
  fun i ↦ (S.block (s i).1).fiberCoord t (a (s i).1) (s i).2.1 (s i).2.2.val

/-- The corresponding single-denominator determinant ratios. -/
def System.ratioTuple (s : Fin n → Exchange a) (t : Z.pt ℂ) : Cn n :=
  fun i ↦ t.eval (S.sectionAt (s i).index) / t.eval (S.sectionAt a)

omit [FiniteDimensional ℂ V] in
/-- Fixed column coordinates are analytic wherever the common determinant
is nonzero, even though a stalk basis was chosen separately at each point. -/
theorem System.fiberTuple_germ (s : Fin n → Exchange a) {u : Cn n → Z.pt ℂ} {z : Cn n}
    (hu : HolAt u z) (ha : (u z).eval (S.sectionAt a) ≠ 0) :
    S.ratioTuple s ∘ u =ᶠ[𝓝 z] S.fiberTuple s ∘ u ∧
    AnalyticAt ℂ (S.ratioTuple s ∘ u) z ∧ AnalyticAt ℂ (S.fiberTuple s ∘ u) z := by
  have he : S.ratioTuple s ∘ u =ᶠ[𝓝 z] S.fiberTuple s ∘ u := by
    filter_upwards [Higgs.eventually_eval_ne (S.reg a) hu.continuousAt ha] with w hw
    exact funext fun i ↦ S.eval_exchange (u w) hw (s i)
  have hr : AnalyticAt ℂ (S.ratioTuple s ∘ u) z := by
    unfold Function.comp ratioTuple
    exact analyticAt_pi_iff.mpr fun i ↦
      Higgs.analyticAt_eval_ratio (S.reg a) (S.reg (s i).index) hu ha
  exact ⟨he,hr,hr.congr he⟩

omit [FiniteDimensional ℂ V] in
/-- First-order comparison only at `z`. The values need not coincide even
at `z`, and the increments can be mixed by an invertible linear map. The
hypothesis is on coordinates of the actual reduced columns, not sections,
all minors, or a pointwise projective identity in a neighbourhood. -/
theorem System.full_rank_of_fiberJet (s : Fin n → Exchange a) {u : Cn n → Z.pt ℂ} {z : Cn n}
    (hu : HolAt u z) (ha : (u z).eval (S.sectionAt a) ≠ 0) {g : Cn n → Cn n}
    (hg : AnalyticAt ℂ g z) (hs : Function.Surjective (fderiv ℂ g z))
    (L : Cn n ≃L[ℂ] Cn n)
    (hjet : (fun w ↦ S.fiberTuple s (u w) - S.fiberTuple s (u z) - L (g w - g z)) =o[𝓝 z]
      fun w ↦ w - z) :
    AnalyticAt ℂ (S.ratioTuple s ∘ u) z ∧
    Function.Surjective (fderiv ℂ (S.ratioTuple s ∘ u) z) := by
  obtain ⟨he,hr,_⟩ := S.fiberTuple_germ s hu ha
  have hl := L.hasFDerivAt.comp z hg.differentiableAt.hasFDerivAt
  have hd : HasFDerivAt (S.fiberTuple s ∘ u) (L.toContinuousLinearMap.comp (fderiv ℂ g z)) z := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply (hjet.add (hasFDerivAt_iff_isLittleO.mp hl)).congr' _ EventuallyEq.rfl
    exact Eventually.of_forall fun w ↦ by simp only [Function.comp_apply, map_sub]; abel
  refine ⟨hr,?_⟩
  rw [he.fderiv_eq, hd.fderiv]
  exact L.surjective.comp hs

end FiberJet

variable {Y : Type} [TopologicalSpace Y] {y : Y} {t : Y → Z.pt ℂ}

/-- Only the ratio, not either raw evaluation, is continuous in a moving
trivialization. This argument does not require a smooth parameter space. -/
private theorem continuousAt_ratio {L : Z.Line} {s r : Z.Raw} (hs : L.Reg s) (hr : L.Reg r)
    (ht : ContinuousAt t y) (hn : (t y).eval s ≠ 0) :
    ContinuousAt (fun z => (t z).eval r / (t z).eval s) y := by
  have h : IsUnit (s (t y).support) := by
    rwa [← isUnit_map_iff (t y).evalOs, ← (t y).eval_def, isUnit_iff_ne_zero]
  obtain ⟨v,hv,hsv⟩ := (hs _).exists_inv h
  have hrv := (hr _).mul hv
  rw [mul_inv_cancel] at hrv
  have hc : ContinuousAt (fun z => (t z).support) y :=
    Scheme.pt.continuous_support.continuousAt.comp ht
  apply (hrv.scheme.holAt_eval.continuousAt.comp ht).congr
  filter_upwards [hc.tendsto.eventually hsv, eventually_eval_ne hs ht hn] with z hz hne
  let w : Z.Raw := v
  change (t z).evalOs (r (t z).support * w (t z).support) = (t z).eval r / (t z).eval s
  have he : (t z).eval s * (t z).eval w = 1 := by
    rw [Scheme.pt.eval_def, Scheme.pt.eval_def, ← map_mul]
    exact (congrArg (t z).evalOs hz).trans (map_one _)
  rw [map_mul, ← (t z).eval_def r, ← (t z).eval_def w, eq_div_iff hne,
    mul_assoc, mul_comm ((t z).eval w), he, mul_one]

/-- Row inclusion is closed off the base locus. Pass to the limit in the
cross-multiplied ratios before dividing by *any* analytic minor. Stalk bases
at nearby points need not be compatible, continuous, or even chosen. -/
theorem Block.liesIn_of_frequently {p : ℤ} (hp : p ∈ M.steps)
    (A : Block Z (stepRank B p) m) (b : Basis (Fin m) ℂ V) {q : Y → Flag M}
    (ht : ContinuousAt t y) (hq : ContinuousAt q y) (hh : ∀ᶠ z in 𝓝 y, q z ∈ B.hood)
    {a} (ha : (t y).eval (A.detSection a) ≠ 0)
    (hr : ∃ᶠ z in 𝓝 y, A.LiesIn b (t z) ((q z).fil p)) : A.LiesIn b (t y) ((q y).fil p) := by
  have h := hh.self_of_nhds
  have hn := eventually_eval_ne (A.reg a) ht ha
  have hc (k) : ContinuousAt (fun z => minor b (graphFrame B (q z) p) k) y :=
    (hol_graph_minor h hp b k).continuousAt.comp hq
  have he (k) : (t y).eval (A.detSection k) / (t y).eval (A.detSection a) *
      minor b (graphFrame B (q y) p) a = minor b (graphFrame B (q y) p) k := by
    have hd := continuousAt_ratio (A.reg a) (A.reg k) ht ha
    apply tendsto_nhds_unique_of_frequently_eq (hd.mul (hc a)).tendsto (hc k).tendsto
    refine (hr.and_eventually (hh.and hn)).mono ?_
    rintro z ⟨hz,hz',hne⟩
    obtain ⟨c,he⟩ := A.eval_graph hz' hz
    rw [he] at hne
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hne
    change (t z).eval (A.detSection k) / (t z).eval (A.detSection a) *
      minor b (graphFrame B (q z) p) a = minor b (graphFrame B (q z) p) k
    rw [he, he, mul_div_mul_left _ _ h1, div_mul_cancel₀ _ h2]
  have hpiv : minor b (graphFrame B (q y) p) a ≠ 0 := by
    obtain ⟨k,hk⟩ := exists_minor b (graphFrame_basis h p).1
    exact fun h0 => hk (by rw [← he k,h0,mul_zero])
  refine A.liesIn_of_eval_graph h ha (div_ne_zero ha hpiv) ?_
  intro k
  have hk := he k
  rw [div_mul_eq_mul_div, div_eq_iff ha] at hk
  rw [div_mul_eq_mul_div, eq_div_iff hpiv, hk, mul_comm]

/-- Comparison at a limit point, including the base locus. At a base point
the scalar is zero; otherwise each block has a nonzero minor and its rows
are determined by the relation test on the corresponding accumulating set. -/
theorem System.eval_graph_of_frequently_ker (S : System Z B m) (b : Basis (Fin m) ℂ V)
    {q : Y → Flag M} (ht : ContinuousAt t y) (hq : ContinuousAt q y)
    (hh : ∀ᶠ z in 𝓝 y, q z ∈ B.hood)
    (hr : ∀ p, ∃ᶠ z in 𝓝 y, ((S.block p).specialize b (t z)).ker ≤
      ((q z).fil p.val).dualAnnihilator) :
    ∃ d : ℂ, ∀ k, (t y).eval (S.sectionAt k) = d * graphCoordinate b B (q y) k := by
  by_cases hn : ∃ a, (t y).eval (S.sectionAt a) ≠ 0
  · obtain ⟨a,ha⟩ := hn
    rw [sectionAt, map_prod, Finset.prod_ne_zero_iff] at ha
    apply S.eval_graph hh.self_of_nhds
    intro p
    apply (S.block p).liesIn_of_frequently (Finset.mem_filter.mp p.property).1 b
      ht hq hh (ha p (Finset.mem_univ _))
    exact ((hr p).and_eventually hh).mono fun z hz ↦
      (((S.block p).ker_le_iff b (t z) (stepRank_eq hz.2 p.val)).mp hz.1).2
  · push Not at hn
    exact ⟨0, fun k ↦ (hn k).trans (zero_mul _).symm⟩

/-- The test sets for different steps can be disjoint. Intersect the *open*
generation loci instead: each contains the corresponding locally dense set.
This yields simultaneous nonvanishing arbitrarily close to the centre. -/
theorem System.frequently_nonzero_of_dense_ker (S : System Z B m) (b : Basis (Fin m) ℂ V)
    {q : Y → Flag M} (ht : Continuous t) (hh : ∀ᶠ z in 𝓝 y, q z ∈ B.hood)
    (hr : ∀ᶠ z in 𝓝 y, ∀ p, ∃ᶠ w in 𝓝 z, ((S.block p).specialize b (t w)).ker ≤
      ((q w).fil p.val).dualAnnihilator) :
    ∃ᶠ z in 𝓝 y, ∃ a, (t z).eval (S.sectionAt a) ≠ 0 := by
  classical
  let G := fun p z ↦ (S.block p).Generates (t z).support
  have ho (p z) (hz : G p z) : ∀ᶠ w in 𝓝 z, G p w := by
    obtain ⟨a,ha⟩ := (S.block p).exists_ne (x := t z) hz
    filter_upwards [eventually_eval_ne ((S.block p).reg a) ht.continuousAt ha] with w hw
    exact ((S.block p).generates_iff_exists_ne (t w)).mpr ⟨a,hw⟩
  have hd : ∀ᶠ z in 𝓝 y, ∀ p, ∃ᶠ w in 𝓝 z, G p w := by
    filter_upwards [hr,hh.eventually_nhds] with z hz hhz
    intro p
    exact ((hz p).and_eventually hhz).mono fun w hw ↦
      (((S.block p).ker_le_iff b (t w) (stepRank_eq hw.2 p.val)).mp hw.1).1
  have joint (s : Finset ↥(jumps B)) : ∃ᶠ z in 𝓝 y, ∀ p ∈ s, G p z := by
    induction s using Finset.induction_on with
    | empty => exact (Eventually.of_forall fun z ↦ by simp).frequently
    | @insert p s _ ih =>
      intro hn
      obtain ⟨z,hz,hdz,hnz⟩ := (ih.and_eventually (hd.and hn.eventually_nhds)).exists
      have hs : ∀ᶠ w in 𝓝 z, ∀ i ∈ s, G i w :=
        (eventually_all_finset s).mpr fun i hi ↦ ho i z (hz i hi)
      obtain ⟨w,hp,hw,hnw⟩ := ((hdz p).and_eventually (hs.and hnz)).exists
      exact hnw (by simp only [Finset.forall_mem_insert]; exact ⟨hp,hw⟩)
  exact (joint Finset.univ).mono fun z hz ↦ S.exists_ne (fun p ↦ hz p (Finset.mem_univ p))

end Comparison
end Higgs.Plucker

namespace Higgs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {T : SchFT ℂ} [IsIntegral T.X] {D : Set T.X}
    {E : ModSh.{0,0,0} T.X.𝒪} {C : Grading (logCotangent T.π D) E} {H : T.X.Line}
    {m : ℕ} {F : Cn (dim T.X) → Flag M} {z : Cn (dim T.X)} {x : T.X.pt ℂ}
    {b : Basis (Fin (dim T.X)) (T.X.Os x.support) (logCotangent T.π D x.support)}
    {R : Fin m → V →ₗ[ℂ] V}

/-- For the actual contraction block, generation at the centre follows from
one immersed horizontal differential. This does not identify its row space. -/
theorem GraphFormula.generates_pluckerBlock (hD : SNC T.π D) {a : Fin m → H.toMod.Hom C.source}
    (hf : GraphFormula F z x C.contraction b (fun i => ModSh.lineCoeff (a i) x.support) R)
    (hh : Horizontal (fun w => (F w).fil) z) (hi : invisible (fun w => (F w).fil) z = ⊥) :
    (C.pluckerBlock hD a).Generates x.support := by
  obtain ⟨j,e,_,he⟩ := hf.basis hh hi
  unfold Plucker.Block.Generates
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨j i,(he i).symm⟩

end Higgs

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- Pull back the selected horizontal chart along one étale inverse branch.
The same representative realizes both horizontality and the prescribed germ. -/
theorem exists_horizontal_periodData_through {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) :
    ∃ D : PeriodData F.period (F.B.base u) (F.q i (F.B.obj u)),
      ChartHorizontal D.W D.flag ∧ ∀ᶠ v in 𝓝 u, D.flag (F.B.base v) = F.q i (F.B.obj v) := by
  rw [F.obj, F.base] at *
  obtain ⟨c,huc,he,hsub⟩ := (P.g.holIsoAt_pt u).exists_chart_subset
    (((F.opened i).preimage (P.v.continuous_pt _)).mem_nhds hi)
  let q := F.q i ∘ P.v.pt ∘ c.symm
  have hx : P.g.pt u ∈ c.target := by rw [← he]; exact c.map_source huc
  have hcenter : q (P.g.pt u) = F.q i (P.v.pt u) := by
    simp only [q, Function.comp_apply, ← he, c.left_inv huc]
  have hm : Set.MapsTo (P.v.pt ∘ c.symm) c.target (F.A i) := fun _ hy ↦ hsub (c.map_target hy)
  have hq : HolOn (F.q i) (F.A i) := by
    rw [F.eq]
    exact fun _ hy ↦ ((L (f.pt i)).hol_extend (F.sub i hy)).comp (f.regAt_pt _)
  have ha : HolOn (P.v.pt ∘ c.symm) c.target := fun _ hy ↦ (P.v.regAt_pt _).comp (c.symm_regAt hy)
  have hol (y) (hy : y ∈ c.target) : HolAt q y := (hq (hm hy)).comp (ha hy)
  have hh : (F.q i (P.v.pt u)).hood ∈ 𝓝 (q (P.g.pt u)) := by
    rw [hcenter]; exact Flag.hood_mem_nhds _
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds hx)
    ((hol _ hx).continuousAt.preimage_mem_nhds hh))
  have rep (y) (hy : y ∈ W) : Quotient.mk (MulAction.orbitRel G (Flag M)) (q y) = F.period y := by
    have hy' := (hW hy).1
    have h := F.lift i (c.symm y) (by rw [F.obj]; exact hsub (c.map_target hy'))
    rw [F.obj, F.base, ← he, c.right_inv hy'] at h
    exact h
  have hhor : ChartHorizontal W q := ChartHorizontal.comp (F.horizontal i) (F.opened i) hq
    (p := P.v.pt ∘ c.symm) (fun _ hy ↦ ha (hW hy).1) (fun _ hy ↦ hm (hW hy).1)
  refine ⟨⟨W,ho,hw,q,hcenter,fun y hy => hol y (hW hy).1,fun _ hy => (hW hy).2,rep⟩,hhor,?_⟩
  filter_upwards [c.open_source.mem_nhds huc] with v hv
  simp only [q, Function.comp_apply, ← he, c.left_inv hv]

/-- Keep the specified point of the finite étale patch and the specified
period chart. The pullback agrees with the original representative as germs,
not only in the orbit space. -/
theorem exists_periodData_through {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) :
    ∃ D : PeriodData F.period (F.B.base u) (F.q i (F.B.obj u)),
      ∀ᶠ v in 𝓝 u, D.flag (F.B.base v) = F.q i (F.B.obj v) := by
  obtain ⟨D,_,he⟩ := F.exists_horizontal_periodData_through hi
  exact ⟨D,he⟩

/-- No lift, rank function, choice of a marking or evaluation compatibility
is an input. This is local around *every* point of the quotient. -/
theorem exists_periodData (x : P.O.ratPt) :
    ∃ B : Flag M, Nonempty (PeriodData F.period x B) := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,_⟩ := F.exists_periodData_through (u := u) (F.mem (F.B.obj u))
  exact ⟨_,⟨D⟩⟩

variable {x : P.O.ratPt} {B : Flag M} {m : ℕ}

/-- A single horizontal lift and a single nonzero pivot work for all jumps
on an open neighbourhood. The local coordinates are evaluated on explicit
normalized bases of the moving filtration, not a proposed algebraic system. -/
theorem exists_local_pivotFrame (x : P.O.ratPt) (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B m) (U : Set P.O.ratPt),
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      ∀ y ∈ U, D.coordinate b y a ≠ 0 ∧
        (∀ p : ↥(jumps B), ∃ e : Basis (Fin (stepRank B p.val)) ℂ ((D.flag y).fil p.val),
          ∀ i, (e i : V) = pivotFrame b a (D.flag y) p i) ∧
        ∀ j, frameProduct b (pivotFrame b a (D.flag y)) j = D.coordinate b y j / D.coordinate b y a ∧
          HolAt (fun w ↦ frameProduct b (pivotFrame b a (D.flag w)) j) y := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem (F.B.obj u))
  obtain ⟨U,a,ho,hx,hs,hp⟩ := D.exists_pivot b
  refine ⟨_,D,a,U,hh,ho,hx,hs,?_⟩
  intro y hy
  refine ⟨(hp y hy).1,fun p ↦ ?_,fun j ↦ ⟨pivotFrame_eval (hp y hy).1 j,?_⟩⟩
  · obtain ⟨e,he,_⟩ := pivotFrame_basis (D.hood y (hs hy)) (hp y hy).1 p
    exact ⟨e,he⟩
  · apply ((hp y hy).2 j).congr
    filter_upwards [ho.eventually_mem hy] with w hw
    exact (pivotFrame_eval (hp w hw).1 j).symm

/-- The all-step indexed family `t` can be arbitrary, e.g. evaluations of a
supplied family of sections. The comparison is only a relation among restricted
covectors at each jump. No equality with the full list of minors is assumed. -/
theorem periodTest_of_step_incidence (D : PeriodData F.period x B) (b : Basis (Fin m) ℂ V)
    {a : StepPivots B m} {U : Set P.O.ratPt} (hs : U ⊆ D.W)
    (ha : ∀ y ∈ U, ∀ p : ↥M.steps, minor b (D.frame y p.val) (a p) ≠ 0)
    (t : P.O.ratPt → StepIndex B m → ℂ)
    (ht : ∀ y ∈ U, ∀ p : ↥(jumps B), Incident b ((D.flag y).fil p.val) (a (jumpStep p))
      (fun k ↦ t y ⟨jumpStep p,k⟩)) : F.PeriodTest U t := by
  intro A hA _ _ hp
  apply Set.Subsingleton.countable
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨c,hc,h⟩ := hp y hy z hz
  rw [← D.represent _ (hs (hA hy)), ← D.represent _ (hs (hA hz))]
  refine congrArg (Quotient.mk _) (flag_eq_of_incident (D.hood _ (hs (hA hy)))
    (D.hood _ (hs (hA hz))) (ha y (hA hy)) (ha z (hA hz)) (t := t y) (t' := t z)
    (ht y (hA hy)) (ht z (hA hz)) ?_)
  exact fun _ ↦ ⟨c,hc,h _,fun _ _ _ ↦ h _⟩

/-- A single neighbourhood, with actual holomorphic normalized bases at *all*
recorded steps. The disjoint list of their ordered minors tests the period and
its jump products recover the normalized determinant-system coordinates. -/
theorem exists_local_step_frames (x : P.O.ratPt) (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : StepPivots B m) (U : Set P.O.ratPt),
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      F.PeriodTest U (stepValues b a ∘ D.flag) ∧
      ∀ y ∈ U,
        (∀ p : ↥M.steps, minor b (D.frame y p.val) (a p) ≠ 0 ∧
          stepValues b a (D.flag y) ⟨p,a p⟩ = 1 ∧
          (∃ e : Basis (Fin (stepRank B p.val)) ℂ ((D.flag y).fil p.val),
            ∀ i, (e i : V) = stepFrame b B (D.flag y) p.val (a p) i) ∧
          ∀ i (l : V →ₗ[ℂ] ℂ), HolAt (fun z ↦ l (stepFrame b B (D.flag z) p.val (a p) i)) y) ∧
        (∀ k : StepIndex B m, stepValues b a (D.flag y) k =
            minor b (D.frame y k.1.val) k.2 / minor b (D.frame y k.1.val) (a k.1) ∧
          HolAt (fun z ↦ stepValues b a (D.flag z) k) y) ∧
        ∀ j : System.Index B m, (∏ p, stepValues b a (D.flag y) ⟨jumpStep p,j p⟩) =
          D.coordinate b y j / D.coordinate b y (jumpPivots a) := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem (F.B.obj u))
  obtain ⟨U,a,ho,hx,hs,ha⟩ := D.exists_step_chart b
  refine ⟨_,D,a,U,hh,ho,hx,hs,F.periodTest_of_step_incidence D b hs ha _ ?_,?_⟩
  · exact fun y hy p ↦ stepValues_incident (D.hood y (hs hy)) (jumpStep p) (ha y hy _)
  intro y hy
  have h := D.hood y (hs hy)
  refine ⟨fun p ↦ ?_,fun k ↦ ?_,prod_stepValues (ha y hy)⟩
  · obtain ⟨e,he,_⟩ := stepFrame_basis h (ha y hy p)
    refine ⟨ha y hy p,?_,⟨e,he⟩,fun i l ↦ ?_⟩
    · exact (stepFrame_eval (ha y hy p) (a p)).trans (div_self (ha y hy p))
    · exact (hol_stepFrame_entry h p.property (ha y hy p) i l).comp (D.hol y (hs hy))
  · refine ⟨stepFrame_eval (ha y hy k.1) k.2,?_⟩
    have hm (j) := (hol_graph_minor h k.1.property b j).comp (D.hol y (hs hy))
    apply ((hm k.2).div (hm (a k.1)) (ha y hy k.1)).congr
    filter_upwards [ho.eventually_mem hy] with z hz
    exact (stepFrame_eval (ha z hz k.1) k.2).symm

/-- A test for the genuine local holomorphic coordinates, with no algebraic
section or hypothesis about its evaluation. -/
theorem periodTest_graph (D : PeriodData F.period x B) (b : Basis (Fin m) ℂ V) :
    F.PeriodTest D.W (D.coordinate b) := by
  intro A hs _ _ hp
  apply Set.Subsingleton.countable
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨c,hc,h⟩ := hp _ hy _ hz
  exact D.period_eq_of_projectively_equal (hs hy) (hs hz) hc h

/-- On one neighbourhood of a prescribed lift, normalize *any* pointwise
spanning rows at a single pivot. The resulting functions are pullbacks of
holomorphic functions on the base. This does not assume continuity of the
rows or a formula for their evaluations, nor identify any global sections. -/
theorem exists_plucker_descent_through {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    let B := F.q i (F.B.obj u)
    ∃ (D : PeriodData F.period (F.B.base u) B) (O : Set P.T.ratPt) (a : System.Index B m),
      ChartHorizontal D.W D.flag ∧ IsOpen O ∧ u ∈ O ∧ IsOpen (F.B.base '' O) ∧
      F.B.base '' O ⊆ D.W ∧ F.PeriodTest (F.B.base '' O) (D.coordinate b) ∧
      (∀ y ∈ F.B.base '' O, D.coordinate b y a ≠ 0 ∧
        ∀ j, HolAt (fun z ↦ D.coordinate b z j / D.coordinate b z a) y) ∧
      (∀ w ∈ O, F.B.obj w ∈ F.A i ∧ D.flag (F.B.base w) = F.q i (F.B.obj w)) ∧
      ∀ v : P.T.ratPt → ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V,
        (∀ w ∈ O, ∀ p, Submodule.span ℂ (Set.range (v w p)) = (F.q i (F.B.obj w)).fil p.val) →
        ∀ w ∈ O, frameProduct b (v w) a ≠ 0 ∧ ∀ j,
          frameProduct b (v w) j / frameProduct b (v w) a =
            D.coordinate b (F.B.base w) j / D.coordinate b (F.B.base w) a ∧
          HolAt (fun z ↦ frameProduct b (v z) j / frameProduct b (v z) a) w := by
  obtain ⟨D,hh,he⟩ := F.exists_horizontal_periodData_through hi
  obtain ⟨U,a,ho,hx,hs,hp⟩ := D.exists_pivot b
  have ht : Continuous F.B.base := by rw [F.base]; exact P.g.continuous_pt _
  have ha := F.B.cont.continuousAt.eventually ((F.opened i).eventually_mem hi)
  obtain ⟨O,hO,hopen,hu⟩ := mem_nhds_iff.mp
    ((ht.continuousAt.eventually (ho.eventually_mem hx)).and (ha.and he))
  have hsub : F.B.base '' O ⊆ U := Set.image_subset_iff.mpr fun _ hw ↦ (hO hw).1
  refine ⟨D,O,a,hh,hopen,hu,F.B.etale.isOpenMap O hopen,hsub.trans hs,
    fun A hA ↦ F.periodTest_graph D b A ((hA.trans hsub).trans hs),
    fun y hy ↦ hp y (hsub hy),fun _ hw ↦ (hO hw).2,?_⟩
  intro v hv
  have ev (w) (hw : w ∈ O) : frameProduct b (v w) a ≠ 0 ∧ ∀ j,
      frameProduct b (v w) j / frameProduct b (v w) a =
        D.coordinate b (F.B.base w) j / D.coordinate b (F.B.base w) a := by
    apply frameProduct_ratios_of_span (D.hood _ (hs (hO hw).1)) _ (hp _ (hO hw).1).1
    rw [(hO hw).2.2]
    exact hv w hw
  intro w hw
  refine ⟨(ev w hw).1,fun j ↦ ⟨(ev w hw).2 j,?_⟩⟩
  have hb : HolAt F.B.base w := by rw [F.base]; exact P.g.regAt_pt _
  apply (((hp _ (hO hw).1).2 j).comp hb).congr
  filter_upwards [hopen.eventually_mem hw] with z hz
  exact ((ev z hz).2 j).symm

/-- Local affine coordinates with no input beyond the selected frame and
point. A fibre of the ratio map has one period value, even without a
connectedness assumption on the fibre. -/
theorem exists_local_plucker (x : P.O.ratPt) :
    let b := finBasis ℂ V
    ∃ (B : Flag M) (D : PeriodData F.period x B) (U : Set P.O.ratPt)
        (a : System.Index B (finrank ℂ V)),
      IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧ F.PeriodTest U (D.coordinate b) ∧
      (∀ y ∈ U, D.coordinate b y a ≠ 0 ∧
        ∀ k, HolAt (fun z => D.coordinate b z k / D.coordinate b z a) y) ∧
      ∀ y ∈ U, ∀ z ∈ U, (∀ k, D.coordinate b y k / D.coordinate b y a =
        D.coordinate b z k / D.coordinate b z a) → F.period y = F.period z := by
  let b := finBasis ℂ V
  obtain ⟨B,⟨D⟩⟩ := F.exists_periodData x
  obtain ⟨U,a,ho,hx,hs,hp⟩ := D.exists_pivot b
  refine ⟨B,D,U,a,ho,hx,hs,fun A hA => F.periodTest_graph D b A (hA.trans hs),hp,?_⟩
  intro y hy z hz he
  have hn := (hp y hy).1
  have hm := (hp z hz).1
  apply D.period_eq_of_projectively_equal (hs hy) (hs hz) (b := b) (div_ne_zero hn hm)
  intro k
  rw [div_mul_eq_mul_div, eq_div_iff hm, mul_comm (D.coordinate b y a)]
  exact (div_eq_div_iff hn hm).mp (he k)

section Differential
attribute [local instance] FinitePatch.sm FinitePatch.irr
open Set TopologicalSpace Q478.Twelve.PeriodFrames

/-- Even after discarding every coordinate except proper single-column
exchanges, a full-rank tuple exists arbitrarily near the centre. Both the
marking and the nonvanishing pivot may be prescribed in advance. -/
theorem frequently_full_rank_exchange (D : PeriodData F.period x B) (b : Basis (Fin m) ℂ V)
    {a : System.Index B m} (ha : D.coordinate b x a ≠ 0)
    (e : Analytic.Chart P.O.ratPt (Cn (dim P.O.X))) (he : x ∈ e.source) :
    ∃ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
      ∃ s : Fin (dim P.O.X) → Exchange a,
        let g := fun w i ↦ D.coordinate b (e.symm w) (s i).index / D.coordinate b (e.symm w) a
        AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) := by
  let n := dim P.O.X
  let U := {y ∈ D.W | D.coordinate b y a ≠ 0}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hn⟩
    exact inter_mem (D.opened.mem_nhds hy) ((D.hol_coordinate b hy a).continuousAt.eventually_ne hn)
  have hx : x ∈ U := ⟨D.mem,ha⟩
  have hs : U ⊆ D.W := fun _ hy ↦ hy.1
  have hp (y) (hy : y ∈ U) : D.coordinate b y a ≠ 0 ∧
      ∀ k, HolAt (fun z ↦ D.coordinate b z k / D.coordinate b z a) y :=
    ⟨hy.2,fun k ↦ (D.hol_coordinate b hy.1 k).div (D.hol_coordinate b hy.1 a) hy.2⟩
  apply frequently_iff.mpr
  intro N hN
  have ht := e.map_source he
  have hxU : e.symm (e x) ∈ U := by rwa [e.left_inv he]
  have hu : ∀ᶠ w in 𝓝 (e x), e.symm w ∈ U :=
    (e.symm_regAt ht).continuousAt.eventually (ho.eventually_mem hxU)
  obtain ⟨W,hW,ow,hw⟩ := mem_nhds_iff.mp (inter_mem hN ((e.open_target.eventually_mem ht).and hu))
  let g := fun w (s : Exchange a) ↦
    D.coordinate b (e.symm w) s.index / D.coordinate b (e.symm w) a
  have ha (w) (h : w ∈ W) (k) : AnalyticAt ℂ (fun z ↦ g z k) w :=
    (((hp _ (hW h).2.2).2 k.index).comp (e.symm_regAt (hW h).2.1)).analyticAt
  have hl (w) (h : w ∈ W) : Light.At g w := by
    refine ⟨W,ow.mem_nhds h,?_⟩
    let A := {z | z ∈ W ∧ g z = g w}
    have hct : (e.symm '' A).Countable := by
      apply (F.countable_period_fibre (F.period (e.symm w))).mono
      rintro _ ⟨z,⟨hz,hg⟩,rfl⟩
      have hz' := hW hz
      have hw' := hW h
      change F.period (e.symm z) = F.period (e.symm w)
      rw [← D.represent _ (hs hz'.2.2), ← D.represent _ (hs hw'.2.2)]
      exact congrArg (Quotient.mk _) (flag_eq_of_exchange (b := b) (a := a)
        (D.hood _ (hs hz'.2.2)) (D.hood _ (hs hw'.2.2)) (hp _ hz'.2.2).1 (hp _ hw'.2.2).1
        (fun s ↦ congrFun hg s))
    have sub : A ⊆ e.target := fun _ hz ↦ (hW hz.1).2.1
    exact (countable_of_injective_of_countable_image (e.symm.injOn.mono sub) hct).isTotallyDisconnected
  obtain ⟨z,hz,r,t,hi⟩ := Light.finite_immersion ow ⟨_,hw⟩ g
    (fun w h k ↦ (ha w h k).contDiffAt) hl
  let f' := fun w (k : Fin r) ↦ g w (t k)
  have hf : AnalyticAt ℂ f' z := analyticAt_pi_iff.mpr fun _ ↦ ha z hz _
  obtain ⟨l,_,hsur⟩ := project_minor (show finrank ℂ (Cn n) = n by
    rw [Module.finrank_pi, Fintype.card_fin]) (fderiv ℂ f' z).toLinearMap hi
  let Q : (Fin r → ℂ) →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (l i)
  obtain ⟨hzN,hzt,hzu⟩ := hW hz
  refine ⟨z,hzN,hzt,hs hzu,(hp _ hzu).1,t ∘ l,(Q.analyticAt _).comp hf,?_⟩
  change Function.Surjective (fderiv ℂ (Q ∘ f') z)
  rw [(Q.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).fderiv]
  exact hsur

/-- There is a *single* tuple of `dim P.O.X` proper exchanges, independent
of the neighbourhood in which one looks for an unramified point. -/
theorem exists_fixed_exchange (D : PeriodData F.period x B) (b : Basis (Fin m) ℂ V)
    {a : System.Index B m} (ha : D.coordinate b x a ≠ 0)
    (e : Analytic.Chart P.O.ratPt (Cn (dim P.O.X))) (he : x ∈ e.source) :
    ∃ s : Fin (dim P.O.X) → Exchange a, ∃ᶠ z in 𝓝 (e x),
      z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
        let g := fun w i ↦ D.coordinate b (e.symm w) (s i).index / D.coordinate b (e.symm w) a
        AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) := by
  apply frequently_exists.mp
  refine (F.frequently_full_rank_exchange D b ha e he).mono ?_
  rintro z ⟨hz,hw,hn,s,hs⟩
  exact ⟨s,hz,hw,hn,hs⟩

/-- One fixed tuple around any prescribed point detects actual immersive
points arbitrarily nearby on the very same horizontal representative. The
centre is not asserted to be immersive. -/
theorem exists_fixed_immersive_exchange (x : P.O.ratPt) (b : Basis (Fin m) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B m)
        (e : Analytic.Chart P.O.ratPt (Cn n)) (s : Fin n → Exchange a),
      ChartHorizontal D.W D.flag ∧ x ∈ e.source ∧ D.coordinate b x a ≠ 0 ∧
      ∃ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
        invisible (fun w ↦ (D.flag (e.symm w)).fil) z = ⊥ ∧
        let g := fun w i ↦ D.coordinate b (e.symm w) (s i).index / D.coordinate b (e.symm w) a
        AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) := by
  obtain ⟨B,D,a,U,hh,_,hx,_,hp⟩ := F.exists_local_pivotFrame x b
  have ha := (hp x hx).1
  have hd : P.O.π.rdim x.val.support = dim P.O.X := by
    unfold dim
    rw [← P.O.π.rdim_eq_dim x.val.support]
    simp
  have hc := P.O.π.hasDim_an (y := Sp.pt (.id ℂ)) x
  rw [hd] at hc
  obtain ⟨e,he⟩ := hc
  obtain ⟨s,hs⟩ := F.exists_fixed_exchange D b ha e he
  refine ⟨B,D,a,e,s,hh,he,ha,hs.mono ?_⟩
  rintro z ⟨hz,hw,hn,hg⟩
  have hF : HolAt (D.flag ∘ e.symm) z := (D.hol _ hw).comp (e.symm_regAt hz)
  exact ⟨hz,hw,hn,invisible_eq_bot_of_exchange hF (D.hood _ hw) hn s hg.2,hg⟩

/-- In a chart about any prescribed point and with one fixed Plücker pivot,
there are arbitrarily close points where `dim P.O.X` ratios have surjective
complex derivative. The tuple may vary and the centre itself can be ramified.
No compactification or algebraic comparison enters this assertion. -/
theorem frequently_full_rank_plucker (x : P.O.ratPt) :
    let b := finBasis ℂ V
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B (finrank ℂ V))
        (e : Analytic.Chart P.O.ratPt (Cn n)),
      x ∈ e.source ∧ D.coordinate b x a ≠ 0 ∧
      ∃ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
        ∃ s : Fin n → System.Index B (finrank ℂ V),
          let g := fun w i => D.coordinate b (e.symm w) (s i) / D.coordinate b (e.symm w) a
          AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) := by
  obtain ⟨B,D,a,e,s,_,he,ha,hf⟩ := F.exists_fixed_immersive_exchange x (finBasis ℂ V)
  refine ⟨B,D,a,e,he,ha,hf.mono ?_⟩
  rintro z ⟨hz,hw,hn,_,hs⟩
  exact ⟨hz,hw,hn,fun i ↦ (s i).index,hs⟩

end Differential

/-- Each jump may be checked on a different locally dense subset of the
specified sheet. The subsets need not have a dense (or nonempty) intersection.
This supplies the row germ used by `exists_plucker_eval_ratios`. -/
theorem eventually_liesIn_of_dense {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {T : SchFT ℂ} {j : P.O ⟶ T}
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hg : ∀ p, (A.block p).Generates (j.pt (F.B.base u)).val.support)
    (hr : ∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w | (A.block p).LiesIn b (j.pt (F.B.base w)).val
      ((F.q i (F.B.obj w)).fil p.val)}) :
    ∀ᶠ v in 𝓝 u, ∀ p, (A.block p).LiesIn b (j.pt (F.B.base v)).val
      ((F.q i (F.B.obj v)).fil p.val) := by
  let t := fun v => (j.pt (F.B.base v)).val
  let q := fun v => F.q i (F.B.obj v)
  have ht : Continuous t := continuous_subtype_val.comp
    ((j.continuous_pt _).comp F.B.etale.continuous)
  have hq : ∀ᶠ v in 𝓝 u, ContinuousAt q v := by
    filter_upwards [F.B.cont.continuousAt.eventually ((F.opened i).eventually_mem hi)] with v hv
    have hc : ContinuousAt (F.q i) (F.B.obj v) := by
      rw [F.eq]
      exact (((L (f.pt i)).hol_extend (F.sub i hv)).comp (f.regAt_pt _)).continuousAt
    exact hc.comp F.B.cont.continuousAt
  have hh := hq.self_of_nhds.eventually (q u).hood_mem_nhds
  apply eventually_all.mpr
  intro p
  obtain ⟨a,ha⟩ := (A.block p).exists_ne (x := t u) (hg p)
  have hn := Higgs.eventually_eval_ne ((A.block p).reg a) ht.continuousAt ha
  filter_upwards [hq,hh.eventually_nhds,hn,hr p] with v hqv hhv hnv hrv
  exact (A.block p).liesIn_of_frequently (Finset.mem_filter.mp p.property).1 b
    ht.continuousAt hqv hhv hnv (mem_closure_iff_frequently.mp hrv)

/-- On the quotient, a single pivot works simultaneously for all the
algebraic and analytic coordinates. Only the germ of row inclusions on the
specified sheet is used. Generation is required only at its centre. -/
theorem exists_plucker_eval_ratios {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {T : SchFT ℂ} {j : P.O ⟶ T}
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hg : ∀ p, (A.block p).Generates (j.pt (F.B.base u)).val.support)
    (hr : ∀ᶠ v in 𝓝 u, ∀ p, (A.block p).LiesIn b (j.pt (F.B.base v)).val
      ((F.q i (F.B.obj v)).fil p.val)) :
    ∃ (D : PeriodData F.period (F.B.base u) (F.q i (F.B.obj u)))
        (U : Set P.O.ratPt) (a : System.Index (F.q i (F.B.obj u)) m),
      IsOpen U ∧ F.B.base u ∈ U ∧ U ⊆ D.W ∧ ∀ y ∈ U,
        (j.pt y).val.eval (A.sectionAt a) ≠ 0 ∧ D.coordinate b y a ≠ 0 ∧
        ∀ k, (j.pt y).val.eval (A.sectionAt k) / (j.pt y).val.eval (A.sectionAt a) =
          D.coordinate b y k / D.coordinate b y a ∧
          HolAt (fun z => (j.pt z).val.eval (A.sectionAt k) / (j.pt z).val.eval (A.sectionAt a)) y := by
  obtain ⟨D,he⟩ := F.exists_periodData_through hi
  have hr' : ∀ᶠ y in 𝓝 (F.B.base u), ∀ p, (A.block p).LiesIn b (j.pt y).val
      ((D.flag y).fil p.val) := by
    rw [← F.B.etale.map_nhds_eq u, eventually_map]
    filter_upwards [he,hr] with v hv hv'
    rw [hv]
    exact hv'
  obtain ⟨a,ha⟩ := A.exists_ne (x := (j.pt (F.B.base u)).val) hg
  have hc : ContinuousAt (fun z => (j.pt z).val) (F.B.base u) :=
    continuousAt_subtype_val.comp (j.continuous_pt _).continuousAt
  have hn := Higgs.eventually_eval_ne (A.reg a) hc ha
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp ((D.opened.eventually_mem D.mem).and (hr'.and hn))
  refine ⟨D,U,a,ho,hu,fun _ hy => (hs hy).1,?_⟩
  intro y hy
  obtain ⟨hw,hrw,hnw⟩ := hs hy
  obtain ⟨hp,hk⟩ := A.eval_graph_ratios (D.hood y hw) hrw hnw
  refine ⟨hnw,hp,fun k => ⟨hk k,?_⟩⟩
  apply ((D.hol_coordinate b hw k).div (D.hol_coordinate b hw a) hp).congr
  filter_upwards [ho.mem_nhds hy] with z hz
  obtain ⟨hw',hrw',hnw'⟩ := hs hz
  exact ((A.eval_graph_ratios (D.hood z hw') hrw' hnw').2 k).symm

/-- A single analytic pivot and an extension of all ratios across the possible
base locus. Only the column relations on a locally dense set for each step
are tested on the specified sheet. No centre generation, nonvanishing minor,
row inclusion, or projective evaluation formula is assumed. The algebraic
pivot need *not* be nonzero at the centre: its nonvanishing locus is open
and dense in `U`. No algebraic system is constructed by this result. -/
theorem exists_plucker_pivot_of_dense_ker {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {T : SchFT ℂ} {j : P.O ⟶ T}
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hr : ∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
      ((A.block p).specialize b (j.pt (F.B.base w)).val).ker ≤
        ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator}) :
    ∃ (D : PeriodData F.period (F.B.base u) (F.q i (F.B.obj u)))
        (U : Set P.O.ratPt) (a : System.Index (F.q i (F.B.obj u)) m),
      IsOpen U ∧ F.B.base u ∈ U ∧ U ⊆ D.W ∧
      IsOpen {z ∈ U | (j.pt z).val.eval (A.sectionAt a) ≠ 0} ∧
      U ⊆ closure {z ∈ U | (j.pt z).val.eval (A.sectionAt a) ≠ 0} ∧
      ∀ y ∈ U, D.coordinate b y a ≠ 0 ∧ ∀ k,
        (j.pt y).val.eval (A.sectionAt k) = (j.pt y).val.eval (A.sectionAt a) *
          (D.coordinate b y k / D.coordinate b y a) ∧
        HolAt (fun z ↦ D.coordinate b z k / D.coordinate b z a) y := by
  obtain ⟨D,he⟩ := F.exists_periodData_through hi
  let t := fun y : P.O.ratPt ↦ (j.pt y).val
  have ht : Continuous t := continuous_subtype_val.comp (j.continuous_pt _)
  have hd : ∀ᶠ y in 𝓝 (F.B.base u), ∀ p, ∃ᶠ z in 𝓝 y,
      ((A.block p).specialize b (t z)).ker ≤ ((D.flag z).fil p.val).dualAnnihilator := by
    apply eventually_all.mpr
    intro p
    rw [← F.B.etale.map_nhds_eq u, eventually_map]
    filter_upwards [he.eventually_nhds,hr p] with v hv hrv
    rw [← F.B.etale.map_nhds_eq v, frequently_map]
    refine ((mem_closure_iff_frequently.mp hrv).and_eventually hv).mono ?_
    rintro w ⟨hw,hw'⟩
    rw [hw']
    exact hw
  obtain ⟨W,a,ho,hx,hs,hp⟩ := D.exists_pivot b
  obtain ⟨U,hu,hU,hc⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and hd)
  have hh (y) (hy : y ∈ U) : ∀ᶠ z in 𝓝 y, D.flag z ∈ (F.q i (F.B.obj u)).hood :=
    (hU.eventually_mem hy).mono fun z hz ↦ D.hood z (hs (hu hz).1)
  have hf (y) (hy : y ∈ U) : ∀ k, (t y).eval (A.sectionAt k) = (t y).eval (A.sectionAt a) *
      (D.coordinate b y k / D.coordinate b y a) := by
    obtain ⟨d,hd'⟩ := A.eval_graph_of_frequently_ker b ht.continuousAt
      (D.hol y (hs (hu hy).1)).continuousAt (hh y hy) (hu hy).2
    change ∀ k, (t y).eval (A.sectionAt k) = d * D.coordinate b y k at hd'
    intro k
    rw [hd',hd',mul_assoc,mul_div_cancel₀ _ (hp y (hu hy).1).1]
  refine ⟨D,U,a,hU,hc,fun _ hy ↦ hs (hu hy).1,?_,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hne⟩
    exact inter_mem (hU.mem_nhds hy) (Higgs.eventually_eval_ne (A.reg a) ht.continuousAt hne)
  · intro y hy
    have hr' := (hU.eventually_mem hy).mono fun _ hz ↦ (hu hz).2
    have hn := A.frequently_nonzero_of_dense_ker b ht (hh y hy) hr'
    apply mem_closure_iff_frequently.mpr
    refine (hn.and_eventually (hU.eventually_mem hy)).mono ?_
    rintro z ⟨⟨k,hk⟩,hz⟩
    rw [hf z hz] at hk
    exact ⟨hz,(mul_ne_zero_iff.mp hk).1⟩
  · intro y hy
    exact ⟨(hp y (hu hy).1).1,fun k ↦ ⟨hf y hy k,(hp y (hu hy).1).2 k⟩⟩

/-- The sparse period test holds on the *whole* neighbourhood, not just away
from base points. Where any retained value is nonzero the denominator cannot
vanish. Generation at the centre and an evaluation formula are not inputs. -/
theorem exists_exchange_test_of_dense_ker {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {T : SchFT ℂ} {j : P.O ⟶ T}
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hr : ∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
      ((A.block p).specialize b (j.pt (F.B.base w)).val).ker ≤
        ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator}) :
    ∃ (U : Set P.O.ratPt) (a : System.Index (F.q i (F.B.obj u)) m),
      IsOpen U ∧ F.B.base u ∈ U ∧
      U ⊆ closure {z ∈ U | (j.pt z).val.eval (A.sectionAt a) ≠ 0} ∧
      F.PeriodTest U (fun y l ↦ (j.pt y).val.eval (A.sectionAt (exchangeIndex a l))) := by
  obtain ⟨D,U,a,ho,hu,hs,_,hd,hf⟩ := F.exists_plucker_pivot_of_dense_ker (j := j) hi A b hr
  refine ⟨U,a,ho,hu,hd,?_⟩
  intro C hC _ hn hp
  have hn' (y) (hy : y ∈ C) : (j.pt y).val.eval (A.sectionAt a) ≠ 0 := by
    obtain ⟨k,hk⟩ := hn y hy
    change (j.pt y).val.eval (A.sectionAt (exchangeIndex a k)) ≠ 0 at hk
    rw [((hf y (hC hy)).2 (exchangeIndex a k)).1] at hk
    exact (mul_ne_zero_iff.mp hk).1
  apply Set.Subsingleton.countable
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨c,_,he⟩ := hp y hy z hz
  have he0 : (j.pt y).val.eval (A.sectionAt a) = c * (j.pt z).val.eval (A.sectionAt a) := he none
  rw [← D.represent _ (hs (hC hy)), ← D.represent _ (hs (hC hz))]
  apply congrArg (Quotient.mk _)
  apply flag_eq_of_exchange (b := b) (a := a) (D.hood _ (hs (hC hy))) (D.hood _ (hs (hC hz)))
    (hf y (hC hy)).1 (hf z (hC hz)).1
  intro l
  have h : (j.pt y).val.eval (A.sectionAt l.index) =
      c * (j.pt z).val.eval (A.sectionAt l.index) := he (some l)
  rw [((hf y (hC hy)).2 l.index).1, ((hf z (hC hz)).2 l.index).1, ← mul_assoc, ← he0] at h
  exact mul_left_cancel₀ (hn' y hy) h

/-- Conditional application to an independently supplied algebraic system on
one smooth projective model. The nonzero value is found off the possible base
locus, and only the sparse subfamily of its sections is used. -/
theorem big_of_plucker_dense_ker {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hr : ∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
      ((A.block p).specialize b (j.pt (F.B.base w)).val).ker ≤
        ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator}) : Big A.line := by
  obtain ⟨U,a,ho,hu,hd,hp⟩ := F.exists_exchange_test_of_dense_ker (j := j) hi A b hr
  obtain ⟨y,hy,hn⟩ := Set.Nonempty.of_closure ⟨_,hd hu⟩
  exact F.big_of_period_test (j := j) (t := A.sectionAt ∘ exchangeIndex a) (i := none)
    (fun l ↦ A.reg (exchangeIndex a l)) ho hy hn hp

end SelectedFrame

namespace Higgs.Plucker.Block
variable {Z : Scheme.{0}} {n m d : ℕ} (A : Block Z n m) {a : Fin n → Fin m}

/-- The specialization with no marking of a flag space. Its domain is the
fixed space of coefficients, including where the columns fail to span. -/
def columnMap (t : Z.pt ℂ) : Cn m →ₗ[ℂ] A.fiber t :=
  (Pi.basisFun ℂ (Fin m)).constr ℂ (A.fiberCol t)

theorem columnMap_basis (t : Z.pt ℂ) (k : Fin m) :
    A.columnMap t (Pi.basisFun ℂ (Fin m) k) = A.fiberCol t k :=
  (Pi.basisFun ℂ (Fin m)).constr_basis ℂ _ k

/-- A generator of the kernel on a pivot chart. All the variation is in the
coefficients, never in a change of basis of the ambient coefficient space. -/
def relation (a : Fin n → Fin m) (k : Fin m) (t : Z.pt ℂ) : Cn m :=
  Pi.basisFun ℂ (Fin m) k - ∑ i, A.fiberCoord t a i k • Pi.basisFun ℂ (Fin m) (a i)

/-- Exact kernel, not just linear dependence of a formal matrix. The pivot
columns lift the basis of the complex fibre, giving a splitting of `columnMap`. -/
theorem span_relation (t : Z.pt ℂ) (ha : t.eval (A.detSection a) ≠ 0) :
    Submodule.span ℂ (Set.range (fun k ↦ A.relation a k t)) = (A.columnMap t).ker := by
  let := t.evalOs.toAlgebra
  obtain ⟨e,he,hc⟩ := A.fiberCoord_basis t ha
  let b := Pi.basisFun ℂ (Fin m)
  let s := e.constr ℂ (b ∘ a)
  have hs (w : A.fiber t) : A.columnMap t (s w) = w := by
    conv => lhs; rw [← e.sum_repr w, map_sum, map_sum]
    simp only [s, Function.comp_apply, map_smul, Basis.constr_basis, b, columnMap_basis, ← he]
    exact e.sum_repr w
  let g : Cn m →ₗ[ℂ] Cn m := LinearMap.id - s.comp (A.columnMap t)
  have hg (k) : g (b k) = A.relation a k t := by
    change b k - s (A.columnMap t (b k)) = _
    simp only [s, b, columnMap_basis, Basis.constr_apply_fintype, Basis.equivFun_apply,
      Function.comp_apply, relation, hc, Basis.coord_apply]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change A.columnMap t (A.relation a k t) = 0
    rw [← hg]
    change A.columnMap t (b k - s (A.columnMap t (b k))) = 0
    rw [map_sub, hs, sub_self]
  intro c hc'
  have hgc : g c = c := by
    change c - s (A.columnMap t c) = c
    rw [LinearMap.mem_ker.mp hc', map_zero, sub_zero]
  rw [← hgc, ← b.sum_repr c, map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul, hg]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

variable {u : Cn d → Z.pt ℂ} {z : Cn d}

/-- A column relation is analytic, and its derivative vanishes in any direction
annihilated by the exchanges of that column. No analytic structure on a family
of stalk bases or any period comparison is used. -/
theorem relation_jet (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0) (k : Fin m) :
    AnalyticAt ℂ (A.relation a k ∘ u) z ∧ ∀ ξ : Cn d,
      (∀ i, fderiv ℂ (fun y ↦ (u y).eval (A.detSection (Function.update a i k)) /
        (u y).eval (A.detSection a)) z ξ = 0) → fderiv ℂ (A.relation a k ∘ u) z ξ = 0 := by
  let g := fun y i ↦ (u y).eval (A.detSection (Function.update a i k)) /
    (u y).eval (A.detSection a)
  let b := Pi.basisFun ℂ (Fin m)
  let P : Cn n →L[ℂ] Cn m := ((Pi.basisFun ℂ (Fin n)).constr ℂ (b ∘ a)).toContinuousLinearMap
  have hg : AnalyticAt ℂ g z := analyticAt_pi_iff.mpr fun i ↦
    analyticAt_eval_ratio (A.reg a) (A.reg (Function.update a i k)) hu ha
  have he : A.relation a k ∘ u =ᶠ[𝓝 z] fun y ↦ b k - (P ∘ g) y := by
    filter_upwards [eventually_eval_ne (A.reg a) hu.continuousAt ha] with y hy
    change A.relation a k (u y) = b k - (Pi.basisFun ℂ (Fin n)).constr ℂ (b ∘ a) (g y)
    simp only [relation, Basis.constr_apply_fintype, Basis.equivFun_apply, Pi.basisFun_repr,
      Function.comp_apply, b, g, A.eval_exchange _ hy]
  refine ⟨(analyticAt_const.sub ((P.analyticAt _).comp hg)).congr he.symm, ?_⟩
  intro ξ hξ
  have hz : fderiv ℂ g z ξ = 0 := by
    funext i
    have hi : fderiv ℂ (fun y ↦ g y i) z ξ = 0 := hξ i
    rw [fderiv_apply hg.differentiableAt i] at hi
    exact hi
  rw [he.fderiv_eq, fderiv_const_sub, (P.hasFDerivAt.comp z hg.differentiableAt.hasFDerivAt).fderiv]
  change -(P (fderiv ℂ g z ξ)) = 0
  rw [hz, map_zero, neg_zero]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {F : Cn d → Flag M}

/-- The derivative of the flag step modulo itself kills the next step by
horizontality. Consequently only generators of the graded pieces are needed. -/
theorem invisible_of_graded_span (hh : Horizontal (fun y ↦ (F y).fil) z) (ξ : Cn d)
    (hs : ∀ p : ↥(jumps (F z)), ∃ W : Submodule ℂ V,
      (F z).fil p.val ≤ W ⊔ (F z).fil (p.val + 1) ∧
      ∀ v ∈ W, fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ v ∈ (F z).fil p.val) :
    ξ ∈ invisible (fun y ↦ (F y).fil) z := by
  apply invisible_of_jumps (hh.continuousAt.eventually (F z).hood_mem_nhds)
  intro p f hf
  obtain ⟨W,hw,hd⟩ := hs p
  let G := fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ
  have hle : (F z).fil p.val ≤ ((F z).fil p.val).comap G.toLinearMap := by
    refine hw.trans (sup_le (fun v hv ↦ hd v hv) ?_)
    intro v hv
    obtain ⟨r,hr,he,hrd⟩ := hh.lift (p.val + 1) v hv
    have hr' : IsSection (fun y ↦ (F y).fil) z p.val r :=
      ⟨hr.hol, hr.mem.mono fun y hy ↦ (F y).pos.anti (by omega) hy⟩
    change fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ v ∈ (F z).fil p.val
    rw [hh.fderiv_graph_of_section (F z).mem_hood hr' ξ v (by rw [he])]
    exact sub_mem (by simpa using hrd ξ) ((F z).graph_mem _ _ _)
  have h : fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ (f z) ∈ (F z).fil p.val :=
    hle hf.mem.self_of_nhds
  rw [hh.fderiv_graph_of_section (F z).mem_hood hf ξ (f z) rfl] at h
  have h' := add_mem h ((F z).graph_mem (F z) p.val (fderiv ℂ f z ξ))
  rwa [sub_add_cancel] at h'

/-- Samples along just a basis of directions give a uniqueness set for first
jets. Each line can be sampled on a different sequence, not necessarily a
real or a two-sided sequence. The centre need not be sampled. -/
theorem uniqueDiff_of_basis_samples {S : Set (Cn d)} (hd : 0 < d)
    (e : Basis (Fin d) ℂ (Cn d))
    (hs : ∀ i, ∃ᶠ t in 𝓝[≠] (0 : ℂ), z + t • e i ∈ S) :
    UniqueDiffWithinAt ℂ S z := by
  have he (i) : e i ∈ tangentConeAt ℂ S z := by
    apply mem_tangentConeAt_of_frequently (𝓝[≠] (0 : ℂ)) (fun t ↦ t⁻¹) (fun t ↦ t • e i) _ (hs i)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact (inv_smul_smul₀ (show t ≠ 0 from ht) (e i)).symm
    · simpa only [zero_smul] using
        (show Continuous (fun t : ℂ ↦ t • e i) by fun_prop).continuousWithinAt
          (s := {0}ᶜ) (x := 0) |>.tendsto
  refine ⟨?_,mem_closure_of_nonempty_tangentConeAt ⟨_,he ⟨0,hd⟩⟩⟩
  have htop : Submodule.span ℂ (tangentConeAt ℂ S z) = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.mpr he)
  rw [htop]
  exact dense_univ

/-- Two differentiable maps have the same value and first derivative if they
agree along a set with spanning tangent cone. No ambient germ equality. -/
theorem jet_eq_of_samples {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s t : Cn d → W} {S : Set (Cn d)} (hs : DifferentiableAt ℂ s z)
    (ht : DifferentiableAt ℂ t z) (hS : UniqueDiffWithinAt ℂ S z)
    (he : s =ᶠ[𝓝[S] z] t) : s z = t z ∧ fderiv ℂ s z = fderiv ℂ t z := by
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hS.mem_closure
  have h0 : s z = t z := tendsto_nhds_unique_of_frequently_eq
    hs.continuousAt.continuousWithinAt.tendsto ht.continuousAt.continuousWithinAt.tendsto he.frequently
  exact ⟨h0,hS.eq hs.hasFDerivAt.hasFDerivWithinAt
    (ht.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq he h0)⟩

/-- A vector need only lie in the moving flag on a first-order sampling set.
Differentiating the graph identity there gives its normal derivative, even
when the vector is not a local section of the filtration. -/
theorem graph_jet_of_section_samples (hh : Horizontal (fun y ↦ (F y).fil) z)
    {p : ℤ} {r : Cn d → V} (hr : DifferentiableAt ℂ r z) {S : Set (Cn d)}
    (hS : UniqueDiffWithinAt ℂ S z) (hm : ∀ᶠ y in 𝓝[S] z, r y ∈ (F y).fil p)
    (ξ : Cn d) :
    fderiv ℂ (fun y ↦ (F z).graph (F y) p) z ξ (r z) - fderiv ℂ r z ξ ∈ (F z).fil p := by
  let G := fun y ↦ (F z).graph (F y) p
  have hg : DifferentiableAt ℂ G z := (hh.analyticAt_graph (F z).mem_hood p).differentiableAt
  have he : (fun y ↦ G y (r y)) =ᶠ[𝓝[S] z] r := by
    have ho := hh.continuousAt.eventually (F z).hood_mem_nhds
    filter_upwards [hm, ho.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact Flag.graph_eq hy' hy
  have hd := (jet_eq_of_samples (hg.clm_apply hr) hr hS he).2
  rw [fderiv_clm_apply hg hr] at hd
  have h := DFunLike.congr_fun hd ξ
  change G z (fderiv ℂ r z ξ) + fderiv ℂ G z ξ (r z) = fderiv ℂ r z ξ at h
  change fderiv ℂ G z ξ (r z) - fderiv ℂ r z ξ ∈ (F z).fil p
  rw [← h, sub_add_cancel_right]
  exact Submodule.neg_mem _ ((F z).graph_mem _ _ _)

/-- The projected kernel only has to land in the step along a set of points
whose tangent cone spans. In particular, no incidence at the centre is assumed. -/
theorem graph_jet_of_kernel_samples (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (p : ℤ) (L : Cn m →L[ℂ] V)
    (hL : UniqueDiffWithinAt ℂ {y | ((A.columnMap (u y)).ker.map L.toLinearMap) ≤ (F y).fil p} z)
    (k : Fin m) (ξ : Cn d) :
    fderiv ℂ (fun y ↦ (F z).graph (F y) p) z ξ (L (A.relation a k (u z))) -
      L (fderiv ℂ (A.relation a k ∘ u) z ξ) ∈ (F z).fil p := by
  have hr := (A.relation_jet hu ha k).1.differentiableAt
  have hd := L.hasFDerivAt.comp z hr.hasFDerivAt
  have h := graph_jet_of_section_samples hh (p := p) hd.differentiableAt hL
  rw [hd.fderiv] at h
  apply h _ ξ
  have hn := eventually_eval_ne (A.reg a) hu.continuousAt ha
  filter_upwards [eventually_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with y hy hne
  apply hy
  refine ⟨A.relation a k (u y),?_,rfl⟩
  rw [← A.span_relation _ hne]
  exact Submodule.subset_span (Set.mem_range_self k)

/-- First-order incidence follows from ordinary incidence of the column
kernel as a germ. The fixed linear map `L` is not required to be injective. -/
theorem graph_jet_of_kernel_germ (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (p : ℤ) (L : Cn m →L[ℂ] V)
    (hL : ∀ᶠ y in 𝓝 z, ((A.columnMap (u y)).ker.map L.toLinearMap) ≤ (F y).fil p)
    (k : Fin m) (ξ : Cn d) :
    fderiv ℂ (fun y ↦ (F z).graph (F y) p) z ξ (L (A.relation a k (u z))) -
      L (fderiv ℂ (A.relation a k ∘ u) z ξ) ∈ (F z).fil p := by
  exact A.graph_jet_of_kernel_samples hu ha hh p L (uniqueDiffWithinAt_of_mem_nhds hL) k ξ

/-- Only a first jet at one point is needed. If each graded piece is covered
by an image of the column relations and their first variations match modulo
the step, a direction killing every exchange is invisible for the flag. -/
theorem invisible_of_relation_jet (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hj : ∀ p : ↥(jumps (F z)), ∃ L : Cn m →L[ℂ] V,
      (F z).fil p.val ≤ ((A.columnMap (u z)).ker.map L.toLinearMap) ⊔ (F z).fil (p.val + 1) ∧
      ∀ k ξ, fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ (L (A.relation a k (u z))) -
        L (fderiv ℂ (A.relation a k ∘ u) z ξ) ∈ (F z).fil p.val)
    (ξ : Cn d) (hξ : ∀ i k, fderiv ℂ (fun y ↦ (u y).eval (A.detSection (Function.update a i k)) /
      (u y).eval (A.detSection a)) z ξ = 0) : ξ ∈ invisible (fun y ↦ (F y).fil) z := by
  apply invisible_of_graded_span hh ξ
  intro p
  obtain ⟨L,hs,hL⟩ := hj p
  refine ⟨_,hs,?_⟩
  let G := fderiv ℂ (fun y ↦ (F z).graph (F y) p.val) z ξ
  have hle : (A.columnMap (u z)).ker ≤ ((F z).fil p.val).comap (G.comp L).toLinearMap := by
    rw [← A.span_relation _ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have hk := hL k ξ
    rw [(A.relation_jet hu ha k).2 ξ (fun i ↦ hξ i k), map_zero, sub_zero] at hk
    exact hk
  rintro _ ⟨v,hv,rfl⟩
  exact hle hv

section Big
variable {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (D : Block T.X (dim T.X) m) {b : Fin (dim T.X) → Fin m}
    {v : Cn (dim T.X) → T.ratPt} {w : Cn (dim T.X)}
    {Q : Cn (dim T.X) → Flag M}

/-- Full rank of the rectangular system of exchanges suffices. The `dim T.X`
sections and the nonsingular square Jacobian are extracted, not supplied. -/
theorem big_of_exchange_kernel (hv : HolAt v w) (hb : (v w).val.eval (D.detSection b) ≠ 0)
    (hk : ∀ ξ : Cn (dim T.X), (∀ i k, fderiv ℂ (fun y ↦
      (v y).val.eval (D.detSection (Function.update b i k)) / (v y).val.eval (D.detSection b))
      w ξ = 0) → ξ = 0) : Big D.line := by
  let e := (Fintype.equivFin (Fin (dim T.X) × Fin m)).symm
  let t := fun l ↦ D.detSection (Function.update b (e l).1 (e l).2)
  let g := fun y l ↦ (v y).val.eval (t l) / (v y).val.eval (D.detSection b)
  have hv' : HolAt (fun y ↦ (v y).val) w := regAt_subtype_val.comp hv
  have hg : AnalyticAt ℂ g w := analyticAt_pi_iff.mpr fun l ↦
    analyticAt_eval_ratio (D.reg b) (D.reg _) hv' hb
  have hi : Function.Injective (fderiv ℂ g w).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro ξ hξ
    apply hk ξ
    intro i k
    have h : fderiv ℂ (fun y ↦ g y (e.symm (i,k))) w ξ = 0 := by
      rw [fderiv_apply hg.differentiableAt]
      exact congrFun hξ (e.symm (i,k))
    simpa only [g, t, Equiv.apply_symm_apply] using h
  obtain ⟨j,_,hs⟩ := project_minor (show finrank ℂ (Cn (dim T.X)) = dim T.X by
    rw [Module.finrank_pi, Fintype.card_fin]) (fderiv ℂ g w).toLinearMap hi
  let P : (Fin (Fintype.card (Fin (dim T.X) × Fin m)) → ℂ) →L[ℂ] Cn (dim T.X) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (j i)
  have := IsProjective.isProper T.π
  refine big_from_chart T.π D.line 1 Nat.one_pos (D.detSection b) (by rw [pow_one]; exact D.reg b)
    (t ∘ j) (fun i ↦ by rw [pow_one]; exact D.reg _) (fun y ↦ (v y).val) w ?_ ?_ ?_
  · filter_upwards [eventually_eval_ne (D.reg b) hv'.continuousAt hb] with y hy
    exact ⟨(v y).property,hy⟩
  · exact (P.analyticAt _).comp hg
  · change Function.Surjective (fderiv ℂ (P ∘ g) w)
    rw [(P.hasFDerivAt.comp w hg.differentiableAt.hasFDerivAt).fderiv]
    exact hs

/-- A one-point criterion with a single block for *all* jumps. There is no
comparison of the values of two Plücker systems on an open set. The first
jet and graded generation conditions on the actual kernel are still inputs. -/
theorem big_of_relation_jet (hv : HolAt v w) (hb : (v w).val.eval (D.detSection b) ≠ 0)
    (hh : Horizontal (fun y ↦ (Q y).fil) w) (hi : invisible (fun y ↦ (Q y).fil) w = ⊥)
    (hj : ∀ p : ↥(jumps (Q w)), ∃ L : Cn m →L[ℂ] V,
      (Q w).fil p.val ≤ ((D.columnMap (v w).val).ker.map L.toLinearMap) ⊔ (Q w).fil (p.val + 1) ∧
      ∀ k ξ, fderiv ℂ (fun y ↦ (Q w).graph (Q y) p.val) w ξ (L (D.relation b k (v w).val)) -
        L (fderiv ℂ (fun y ↦ D.relation b k (v y).val) w ξ) ∈ (Q w).fil p.val) : Big D.line := by
  apply D.big_of_exchange_kernel hv hb
  intro ξ hξ
  have h := D.invisible_of_relation_jet (u := fun y ↦ (v y).val) (regAt_subtype_val.comp hv)
    hb hh hj ξ hξ
  rwa [hi, Submodule.mem_bot] at h

end Big
end Higgs.Plucker.Block

namespace Higgs
variable {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π] {D : Set T.X}
    {E : ModSh.{0,0,0} T.X.𝒪} {C : Grading (logCotangent T.π D) E} {H : T.X.Line}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {m : ℕ} {F : Cn (dim T.X) → Flag M} {z : Cn (dim T.X)}
    {u : Cn (dim T.X) → T.ratPt} {a : Fin m → H.toMod.Hom C.source}
    {b : Basis (Fin (dim T.X)) (T.X.Os (u z).val.support) (logCotangent T.π D (u z).val.support)}
    {R : Fin m → V →ₗ[ℂ] V}

/-- Conditional application to the actual logarithmic contraction. At a single
immersive point the graph comparison supplies generation and hence a pivot.
The remaining geometric input concerns images of the kernel of the reduced
columns on first-order uniqueness sets, not a postulated evaluation formula
or a global lift of the flag. -/
theorem big_log_of_kernel_samples (hD : SNC T.π D) (hu : HolAt u z)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hi : invisible (fun y ↦ (F y).fil) z = ⊥)
    (hf : GraphFormula F z (u z).val C.contraction b
      (fun i ↦ ModSh.lineCoeff (a i) (u z).val.support) R)
    (hk : ∀ p : ↥(Plucker.jumps (F z)), ∃ L : Cn m →L[ℂ] V,
      (F z).fil p.val ≤ (((C.pluckerBlock hD a).columnMap (u z).val).ker.map L.toLinearMap) ⊔
        (F z).fil (p.val + 1) ∧
      UniqueDiffWithinAt ℂ {y | (((C.pluckerBlock hD a).columnMap (u y).val).ker.map L.toLinearMap) ≤
        (F y).fil p.val} z) (hH : QEff H) : Big (logCanonical T.π D) := by
  let A := C.pluckerBlock hD a
  obtain ⟨j,hj⟩ := A.exists_ne (x := (u z).val) (hf.generates_pluckerBlock (a := a) hD hh hi)
  have hbig : Big A.line := by
    apply A.big_of_relation_jet hu hj hh hi
    intro p
    obtain ⟨L,hs,hl⟩ := hk p
    exact ⟨L,hs,A.graph_jet_of_kernel_samples (u := fun y ↦ (u y).val)
      (regAt_subtype_val.comp hu) hj hh p.val L hl⟩
  change Big ((logCotangent T.π D).detLine / H ^ dim T.X) at hbig
  apply (sncn_of_dim hD).logCanonical_iso.big_iff.mpr
  simpa only [div_mul_cancel] using hbig.mul_qEff (hH.pow (dim T.X))

/-- On a positive-dimensional model it suffices to test incidence on arbitrarily
small nonzero scalar multiples of each of a basis of tangent directions. The
basis, the readout and the sampling sequences may depend on the step. -/
theorem big_log_of_kernel_basis_samples (hd : 0 < dim T.X) (hD : SNC T.π D) (hu : HolAt u z)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hi : invisible (fun y ↦ (F y).fil) z = ⊥)
    (hf : GraphFormula F z (u z).val C.contraction b
      (fun i ↦ ModSh.lineCoeff (a i) (u z).val.support) R)
    (hk : ∀ p : ↥(Plucker.jumps (F z)), ∃ L : Cn m →L[ℂ] V,
      (F z).fil p.val ≤ (((C.pluckerBlock hD a).columnMap (u z).val).ker.map L.toLinearMap) ⊔
        (F z).fil (p.val + 1) ∧
      ∃ e : Basis (Fin (dim T.X)) ℂ (Cn (dim T.X)),
        ∀ i, ∃ᶠ t in 𝓝[≠] (0 : ℂ),
          (((C.pluckerBlock hD a).columnMap (u (z + t • e i)).val).ker.map L.toLinearMap) ≤
            (F (z + t • e i)).fil p.val) (hH : QEff H) : Big (logCanonical T.π D) := by
  refine big_log_of_kernel_samples hD hu hh hi hf ?_ hH
  intro p
  obtain ⟨L,hs,e,h⟩ := hk p
  exact ⟨L,hs,Plucker.Block.uniqueDiff_of_basis_samples hd e h⟩

/-- The neighbourhood version also applies in dimension zero. -/
theorem big_log_of_kernel_germs (hD : SNC T.π D) (hu : HolAt u z)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hi : invisible (fun y ↦ (F y).fil) z = ⊥)
    (hf : GraphFormula F z (u z).val C.contraction b
      (fun i ↦ ModSh.lineCoeff (a i) (u z).val.support) R)
    (hk : ∀ p : ↥(Plucker.jumps (F z)), ∃ L : Cn m →L[ℂ] V,
      (F z).fil p.val ≤ (((C.pluckerBlock hD a).columnMap (u z).val).ker.map L.toLinearMap) ⊔
        (F z).fil (p.val + 1) ∧
      ∀ᶠ y in 𝓝 z, (((C.pluckerBlock hD a).columnMap (u y).val).ker.map L.toLinearMap) ≤
        (F y).fil p.val) (hH : QEff H) : Big (logCanonical T.π D) := by
  refine big_log_of_kernel_samples hD hu hh hi hf ?_ hH
  intro p
  obtain ⟨L,hs,h⟩ := hk p
  exact ⟨L,hs,uniqueDiffWithinAt_of_mem_nhds h⟩

end Higgs

namespace Higgs.Plucker
variable {d m : ℕ} {z : Cn d}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {F : Cn d → Flag M}

/-- The Segre product is a polynomial in the whole family of row vectors,
including at dependent rows. -/
theorem differentiable_frameProduct (b : Basis (Fin m) ℂ V) (j : System.Index B m) :
    Differentiable ℂ (fun v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V ↦
      frameProduct b v j) := by
  simp only [frameProduct, minor, Matrix.det_apply', Matrix.of_apply]
  have hc (i : Fin m) : Differentiable ℂ (b.coord i) :=
    (b.coord i).toContinuousLinearMap.differentiable
  fun_prop

/-- Project each moving row back into the actual moving step. If the row
already lies in the step on a first-order uniqueness set, projection changes
neither the value nor the first derivative of any product of minors. The sets
may differ for every row; even the intersection of all samples may be empty. -/
theorem frameProduct_projection_jet (b : Basis (Fin m) ℂ V) (hz : F z ∈ B.hood)
    (hh : Horizontal (fun y ↦ (F y).fil) z)
    {v : Cn d → ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V}
    (hv : ∀ p i, DifferentiableAt ℂ (fun y ↦ v y p i) z)
    (hs : ∀ p i, UniqueDiffWithinAt ℂ {y | v y p i ∈ (F y).fil p.val} z)
    (j : System.Index B m) :
    let w := fun y (p : ↥(jumps B)) i ↦ B.graph (F y) p.val (v y p i)
    frameProduct b (v z) j = frameProduct b (w z) j ∧
    DifferentiableAt ℂ (fun y ↦ frameProduct b (w y) j) z ∧
    HasFDerivAt (fun y ↦ frameProduct b (v y) j)
      (fderiv ℂ (fun y ↦ frameProduct b (w y) j) z) z := by
  intro w
  have hw (p) (i) : DifferentiableAt ℂ (fun y ↦ w y p i) z :=
    (hh.analyticAt_graph hz p.val).differentiableAt.clm_apply (hv p i)
  have he (p) (i) : v z p i = w z p i ∧
      fderiv ℂ (fun y ↦ v y p i) z = fderiv ℂ (fun y ↦ w y p i) z := by
    apply Block.jet_eq_of_samples (hv p i) (hw p i) (hs p i)
    have ho := hh.continuousAt.eventually (B.open_hood.eventually_mem hz)
    filter_upwards [eventually_mem_nhdsWithin,ho.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact (Flag.graph_eq hy' hy).symm
  have h0 : v z = w z := funext fun p ↦ funext fun i ↦ (he p i).1
  have h₁ : DifferentiableAt ℂ v z := differentiableAt_pi.mpr fun p ↦ differentiableAt_pi.mpr (hv p)
  have h₂ : DifferentiableAt ℂ w z := differentiableAt_pi.mpr fun p ↦ differentiableAt_pi.mpr (hw p)
  have h' : fderiv ℂ v z = fderiv ℂ w z := by
    rw [fderiv_pi (differentiableAt_pi.mp h₁),fderiv_pi (differentiableAt_pi.mp h₂)]
    congr 1
    funext p
    rw [fderiv_pi (hv p),fderiv_pi (hw p)]
    exact congrArg ContinuousLinearMap.pi (funext fun i ↦ (he p i).2)
  let g := fun t ↦ frameProduct b t j
  have hg : Differentiable ℂ g := differentiable_frameProduct b j
  refine ⟨congrArg g h0,(hg _).comp z h₂,?_⟩
  change HasFDerivAt (g ∘ v) (fderiv ℂ (g ∘ w) z) z
  rw [fderiv_comp z (hg _) h₂, ← h0, ← h']
  exact (hg _).hasFDerivAt.comp z h₁.hasFDerivAt

/-- First-order homogeneous evaluation, without assuming a common sample or
an independent family of rows. Only the *graph* denominator must be nonzero:
the comparison still holds at a base point of the proposed row products. -/
theorem frameProduct_jet_of_row_samples (b : Basis (Fin m) ℂ V) (hz : F z ∈ B.hood)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hf : HolAt F z)
    {a : System.Index B m} (ha : graphCoordinate b B (F z) a ≠ 0)
    {v : Cn d → ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V}
    (hv : ∀ p i, DifferentiableAt ℂ (fun y ↦ v y p i) z)
    (hs : ∀ p i, UniqueDiffWithinAt ℂ {y | v y p i ∈ (F y).fil p.val} z)
    (j : System.Index B m) :
    let g := fun y ↦ graphCoordinate b B (F y) j / graphCoordinate b B (F y) a
    frameProduct b (v z) j = frameProduct b (v z) a * g z ∧
    HasFDerivAt (fun y ↦ frameProduct b (v y) j)
      (fderiv ℂ (fun y ↦ frameProduct b (v y) a * g y) z) z := by
  intro g
  let w := fun y (p : ↥(jumps B)) i ↦ B.graph (F y) p.val (v y p i)
  have hg : DifferentiableAt ℂ g z :=
    (((hol_graphCoordinate hz b j).div (hol_graphCoordinate hz b a) ha).comp hf).analyticAt.differentiableAt
  have he : (fun y ↦ frameProduct b (w y) j) =ᶠ[𝓝 z] fun y ↦ frameProduct b (w y) a * g y := by
    filter_upwards [hf.continuousAt.eventually (B.open_hood.eventually_mem hz),
      ((hol_graphCoordinate hz b a).comp hf).continuousAt.eventually_ne ha] with y hy hne
    choose C _ hc using fun p : ↥(jumps B) ↦ minors_in_graph hy (p := p.val) b (v := w y p)
      (fun i ↦ B.graph_mem (F y) p.val (v y p i))
    have h (k : System.Index B m) : frameProduct b (w y) k =
        (∏ p, (C p).det) * graphCoordinate b B (F y) k := by
      rw [frameProduct,graphCoordinate,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ hc p (k p)
    change frameProduct b (w y) j = frameProduct b (w y) a * g y
    change graphCoordinate b B (F y) a ≠ 0 at hne
    unfold g
    rw [h,h,mul_assoc,mul_div_cancel₀ _ hne]
  obtain ⟨h₀,hw,hd⟩ := frameProduct_projection_jet b hz hh hv hs a
  obtain ⟨h₁,_,hd'⟩ := frameProduct_projection_jet b hz hh hv hs j
  refine ⟨h₁.trans (he.eq_of_nhds.trans (congrArg (· * g z) h₀.symm)),?_⟩
  rw [fderiv_fun_mul hd.differentiableAt hg,hd.fderiv,h₀,← fderiv_fun_mul hw hg,← he.fderiv_eq]
  exact hd'

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- At a prescribed point of the selected sheet, one horizontal lift and
one base pivot work for all chart dimensions, differentiable row families
and samples. Individual rows need only be incident to the original flag
on sets with spanning tangent cone. The rows need not be a frame, even at
the centre. This concerns first jets only, not any global sections. -/
theorem exists_plucker_jet_through {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    let B := F.q i (F.B.obj u)
    ∃ (D : PeriodData F.period (F.B.base u) B) (a : System.Index B m),
      ChartHorizontal D.W D.flag ∧ D.coordinate b (F.B.base u) a ≠ 0 ∧
      (∀ᶠ w in 𝓝 u, D.flag (F.B.base w) = F.q i (F.B.obj w)) ∧
      ∀ {d : ℕ} (e : Analytic.Chart P.T.ratPt (Cn d)), u ∈ e.source →
        ∀ v : Cn d → ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V,
        (∀ p k, DifferentiableAt ℂ (fun y ↦ v y p k) (e u)) →
        (∀ p k, UniqueDiffWithinAt ℂ {y | v y p k ∈ (F.q i (F.B.obj (e.symm y))).fil p.val} (e u)) →
        ∀ j, let r := fun y ↦ D.coordinate b (F.B.base (e.symm y)) j /
                               D.coordinate b (F.B.base (e.symm y)) a
             AnalyticAt ℂ r (e u) ∧ frameProduct b (v (e u)) j = frameProduct b (v (e u)) a * r (e u) ∧
             HasFDerivAt (fun y ↦ frameProduct b (v y) j)
               (fderiv ℂ (fun y ↦ frameProduct b (v y) a * r y) (e u)) (e u) := by
  intro B
  obtain ⟨D,hh,he⟩ := F.exists_horizontal_periodData_through hi
  obtain ⟨a,ha⟩ := D.exists_ne b D.mem
  refine ⟨D,a,hh,ha,he,?_⟩
  intro d e hu v hv hs j r
  have ht := e.map_source hu
  have hc := e.symm_regAt ht
  have hb (w) : HolAt F.B.base w := by rw [F.base]; exact P.g.regAt_pt _
  have hw : F.B.base (e.symm (e u)) ∈ D.W := by rw [e.left_inv hu]; exact D.mem
  have hn : D.coordinate b (F.B.base (e.symm (e u))) a ≠ 0 := by rw [e.left_inv hu]; exact ha
  have hhor : ChartHorizontal (F.B.base ⁻¹' D.W) (D.flag ∘ F.B.base) :=
    ChartHorizontal.comp hh D.opened D.hol (p := F.B.base) (fun w _ ↦ hb w) (fun _ h ↦ h)
  let q := fun y ↦ D.flag (F.B.base (e.symm y))
  have hbase : HolAt (F.B.base ∘ e.symm) (e u) := (hb _).comp (f := e.symm) hc
  have hq : HolAt q (e u) := (D.hol _ hw).comp (f := F.B.base ∘ e.symm) hbase
  have he' : ∀ᶠ y in 𝓝 (e u), q y = F.q i (F.B.obj (e.symm y)) := by
    have ht' : Tendsto e.symm (𝓝 (e u)) (𝓝 u) := by
      simpa only [e.left_inv hu] using hc.continuousAt.tendsto
    exact ht'.eventually he
  have hs' (p k) : UniqueDiffWithinAt ℂ {y | v y p k ∈ (q y).fil p.val} (e u) := by
    apply ((hs p k).inter he').mono
    rintro y ⟨hy,heq⟩
    change v y p k ∈ (q y).fil p.val
    rw [show q y = F.q i (F.B.obj (e.symm y)) from heq]
    exact hy
  have hr : HolAt r (e u) :=
    ((D.hol_coordinate b hw j).div (D.hol_coordinate b hw a) hn).comp (f := F.B.base ∘ e.symm) hbase
  exact ⟨hr.analyticAt,frameProduct_jet_of_row_samples (F := q) (a := a) (v := v) b (D.hood _ hw)
    (hhor e _ ht hw) hq hn hv hs' j⟩

end SelectedFrame

namespace Higgs.Plucker.Coframe
variable {n : ℕ} (g : Cn n → Cn n) (z : Cn n)

/-- Local cotangent coordinates of an exchange tuple, not algebraic sections. -/
def form (i : Fin n) (y : Cn n) : StrongDual ℂ (Cn n) := fderiv ℂ (fun w ↦ g w i) y

/-- The differential of the centred sum of squares divided by two. The pairing is
complex bilinear; there is no complex conjugation in this holomorphic form. -/
def probe (y : Cn n) : StrongDual ℂ (Cn n) := ∑ i, (g y i - g z i) • form g i y

variable {g z}

theorem basis (hg : AnalyticAt ℂ g z) (hs : Function.Surjective (fderiv ℂ g z)) :
    ∃ b : Basis (Fin n) ℂ (StrongDual ℂ (Cn n)), ∀ i, b i = form g i z := by
  let D := (fderiv ℂ g z).toLinearMap
  have hi : Function.Injective D := LinearMap.injective_iff_surjective.mpr hs
  let e := LinearEquiv.ofBijective D ⟨hi,hs⟩
  let b := (Pi.basisFun ℂ (Fin n)).dualBasis.map (e.dualMap.trans LinearMap.toContinuousLinearMap)
  refine ⟨b,fun i ↦ ?_⟩
  ext ξ
  rw [form, fderiv_apply hg.differentiableAt i]
  change (Pi.basisFun ℂ (Fin n)).dualBasis i (e ξ) = _
  rw [Basis.dualBasis_apply, Pi.basisFun_repr]
  rfl

theorem eventually_basis (hg : AnalyticAt ℂ g z) (hs : Function.Surjective (fderiv ℂ g z)) :
    ∀ᶠ y in 𝓝 z, (∀ i, AnalyticAt ℂ (form g i) y) ∧
      ∃ b : Basis (Fin n) ℂ (StrongDual ℂ (Cn n)), ∀ i, b i = form g i y := by
  have hi : Function.Injective (fderiv ℂ g z).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hs
  have hv : (fderiv ℂ g z).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (fderiv ℂ g z) (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  filter_upwards [hg.eventually_analyticAt,
    hg.fderiv.continuousAt.eventually hv.eventually_nhds] with y hy hy'
  exact ⟨fun i ↦ (analyticAt_pi_iff.mp hy i).fderiv, basis hy hy'.surjective⟩

theorem probe_zero : probe g z z = 0 := by
  unfold probe
  apply Finset.sum_eq_zero
  intro i _
  rw [sub_self]
  exact zero_smul ℂ (form g i z)

theorem analyticAt_probe (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (probe g z) z := by
  unfold probe
  apply Finset.analyticAt_fun_sum
  intro i _
  have hi := analyticAt_pi_iff.mp hg i
  exact (hi.sub analyticAt_const).smul hi.fderiv

/-- The first variation of the last column ignores the variation of the coframe.
In particular it is expressed entirely in terms of first derivatives of `g`. -/
theorem probe_jet (hg : AnalyticAt ℂ g z) (ξ : Cn n) :
    fderiv ℂ (probe g z) z ξ = ∑ i, (fderiv ℂ g z ξ i) • form g i z := by
  have ht (i : Fin n) : HasFDerivAt (fun y ↦ (g y i - g z i) • form g i y)
      ((form g i z).smulRight (form g i z)) z := by
    have hi := analyticAt_pi_iff.mp hg i
    have h := (hi.differentiableAt.hasFDerivAt.sub_const (g z i)).smul
      hi.fderiv.differentiableAt.hasFDerivAt
    simp only [sub_self, zero_smul, zero_add] at h
    exact h
  unfold probe
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ ht i)).fderiv,
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply]
  have he : form g i z ξ = fderiv ℂ g z ξ i := by
    rw [form, fderiv_apply hg.differentiableAt]
    rfl
  rw [he]

/-- In an unramified exchange chart the probe is a holomorphic cotangent form with
transverse zero. This includes the empty coframe in dimension zero. -/
theorem probe_transverse (hg : AnalyticAt ℂ g z) (hs : Function.Surjective (fderiv ℂ g z)) :
    Function.Injective (fderiv ℂ (probe g z) z) := by
  obtain ⟨b,hb⟩ := basis hg hs
  have hi : Function.Injective (fderiv ℂ g z).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hs
  apply (injective_iff_map_eq_zero _).mpr
  intro ξ hξ
  rw [probe_jet hg] at hξ
  simp only [← hb] at hξ
  apply hi
  rw [map_zero]
  exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hξ)

end Higgs.Plucker.Coframe

namespace Higgs.Plucker.Block
variable {Z : Scheme.{0}} {n m d : ℕ} (A : Block Z n m) {a : Fin n → Fin m}

/-- Nonvanishing of a prescribed pivot can be checked after reading its columns
in an arbitrary complex vector space, even if the reading is not assumed faithful. -/
theorem detSection_ne_of_independent {W : Type} [AddCommGroup W] [Module ℂ W]
    (t : Z.pt ℂ) (r : A.fiber t →ₗ[ℂ] W)
    (hi : LinearIndependent ℂ (fun i ↦ r (A.fiberCol t (a i)))) :
    t.eval (A.detSection a) ≠ 0 := by
  let := t.evalOs.toAlgebra
  obtain ⟨e⟩ := A.rank.exists_os_basis t.support
  let b := e.baseChange ℂ
  let := Module.Finite.of_basis b
  let v := fun i ↦ A.fiberCol t (a i)
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp r hi
  have ht : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv, finrank_eq_card_basis b]
  have hn := isUnit_iff_ne_zero.mp (b.is_basis_iff_det.mp ⟨hv,ht⟩)
  rw [Scheme.pt.eval_def, detSection, A.rank.volume_basis e, map_mul]
  refine mul_ne_zero (isUnit_iff_ne_zero.mp ((A.rank.isUnit_volume_basis e).map t.evalOs)) ?_
  have he : t.evalOs (e.det fun i ↦ ModSh.lineCoeff (A.col (a i)) t.support) = b.det v := by
    rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp only [Basis.toMatrix_apply, v, b, fiberCol,
      Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    rfl
  rwa [he]

/-- Fibre coordinates are determinant ratios regardless of how the fibre is read.
The reading need not be an isomorphism, a marking or an analytic trivialization. -/
theorem read_exchange {W : Type} [AddCommGroup W] [Module ℂ W] (t : Z.pt ℂ)
    (r : A.fiber t →ₗ[ℂ] W) (ha : t.eval (A.detSection a) ≠ 0) (k : Fin m) :
    r (A.fiberCol t k) = ∑ i, (t.eval (A.detSection (Function.update a i k)) /
      t.eval (A.detSection a)) • r (A.fiberCol t (a i)) := by
  let := t.evalOs.toAlgebra
  obtain ⟨b,hb,hc⟩ := A.fiberCoord_basis t ha
  simp only [A.eval_exchange _ ha, hc, ← hb, ← map_smul, ← map_sum, Basis.coord_apply]
  rw [b.sum_repr]

section Variation
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Directional difference quotients suffice for a moving frame. At a zero of all
coefficients only continuity of the frame at the point is required. -/
private theorem jet_of_vanishing_coefficients {f : Cn d → W} {z : Cn d}
    (c : Fin n → Cn d → ℂ) (p : Fin n → Cn d → W)
    (he : ∀ᶠ y in 𝓝 z, f y = ∑ i, c i y • p i y)
    (hc : ∀ i, DifferentiableAt ℂ (c i) z) (hz : ∀ i, c i z = 0)
    (hp : ∀ i, ContinuousAt (p i) z) (hf : DifferentiableAt ℂ f z) (ξ : Cn d) :
    fderiv ℂ f z ξ = ∑ i, fderiv ℂ (c i) z ξ • p i z := by
  let l : ℂ → Cn d := fun t ↦ z + t • ξ
  have h0 : l 0 = z := by simp [l]
  have hl : HasDerivAt l ξ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const ξ).const_add z
  have ht : Tendsto l (𝓝[≠] 0) (𝓝 z) := h0 ▸ hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {q : Cn d → Y}
      (hd : DifferentiableAt ℂ q z) (hv : q z = 0) :
      Tendsto (fun t : ℂ ↦ t⁻¹ • q (l t)) (𝓝[≠] 0) (𝓝 (fderiv ℂ q z ξ)) := by
    have hd' : HasFDerivAt q (fderiv ℂ q z) (l 0) := h0.symm ▸ hd.hasFDerivAt
    simpa only [Function.comp_apply, zero_add, h0, hv, sub_zero] using
      (hd'.comp_hasDerivAt 0 hl).tendsto_slope_zero
  have hlim (i : Fin n) : Tendsto (fun t : ℂ ↦ (t⁻¹ • c i (l t)) • p i (l t))
      (𝓝[≠] 0) (𝓝 (fderiv ℂ (c i) z ξ • p i z)) :=
    (hq (hc i) (hz i)).smul ((hp i).tendsto.comp ht)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
  have hf0 : f z = 0 := by simp only [he.self_of_nhds, hz, zero_smul, Finset.sum_const_zero]
  apply tendsto_nhds_unique (hq hf hf0)
  refine hsum.congr' ?_
  filter_upwards [ht.eventually he] with t ht'
  rw [ht', Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_assoc _ _ _

variable {u : Cn d → Z.pt ℂ} {z : Cn d}

/-- If a column vanishes in a frame at the centre, its first variation is
controlled by exchange minors. No derivatives of the frame itself are needed. -/
theorem read_zero_jet (hu : HolAt u z) (r : ∀ y, A.fiber (u y) →ₗ[ℂ] W)
    (hi : LinearIndependent ℂ (fun i ↦ r z (A.fiberCol (u z) (a i))))
    (hc : ∀ i, ContinuousAt (fun y ↦ r y (A.fiberCol (u y) (a i))) z)
    (k : Fin m) (hk : r z (A.fiberCol (u z) k) = 0)
    (hf : DifferentiableAt ℂ (fun y ↦ r y (A.fiberCol (u y) k)) z) (ξ : Cn d) :
    fderiv ℂ (fun y ↦ r y (A.fiberCol (u y) k)) z ξ =
      ∑ i, fderiv ℂ (fun y ↦ (u y).eval (A.detSection (Function.update a i k)) /
        (u y).eval (A.detSection a)) z ξ • r z (A.fiberCol (u z) (a i)) := by
  have ha := A.detSection_ne_of_independent (u z) (r z) hi
  let c := fun i y ↦ (u y).eval (A.detSection (Function.update a i k)) / (u y).eval (A.detSection a)
  let p := fun i y ↦ r y (A.fiberCol (u y) (a i))
  have hz : ∀ i, c i z = 0 := Fintype.linearIndependent_iff.mp hi (fun i ↦ c i z)
    ((A.read_exchange _ (r z) ha k).symm.trans hk)
  refine jet_of_vanishing_coefficients c p ?_ ?_ hz hc hf ξ
  · filter_upwards [eventually_eval_ne (A.reg a) hu.continuousAt ha] with y hy
    exact A.read_exchange _ (r y) hy k
  · exact fun i ↦ (analyticAt_eval_ratio (A.reg a) (A.reg _) hu ha).differentiableAt

end Variation

section Probe
variable {u : Cn n → Z.pt ℂ} {z : Cn n} {g : Cn n → Cn n}

/-- A first-order comparison at just one point. The pivot columns only have to
match `dgᵢ` in the central fibre; the final column has to reproduce the zero and
the first derivative of the probe. The individual algebraic ratios then reproduce
the *centred* analytic exchange coordinates to first order, not on a neighbourhood. -/
theorem exchange_jet_of_probe (hu : HolAt u z) (hg : AnalyticAt ℂ g z)
    (hs : Function.Surjective (fderiv ℂ g z))
    (r : ∀ y, A.fiber (u y) →ₗ[ℂ] StrongDual ℂ (Cn n))
    (hp : ∀ i, r z (A.fiberCol (u z) (a i)) = Coframe.form g i z)
    (hc : ∀ i, ContinuousAt (fun y ↦ r y (A.fiberCol (u y) (a i))) z)
    (k : Fin m) (hk : r z (A.fiberCol (u z) k) = 0)
    (hj : HasFDerivAt (fun y ↦ r y (A.fiberCol (u y) k)) (fderiv ℂ (Coframe.probe g z) z) z) :
    (u z).eval (A.detSection a) ≠ 0 ∧
      let t := fun y i ↦ (u y).eval (A.detSection (Function.update a i k)) /
        (u y).eval (A.detSection a)
      t z = 0 ∧ HasFDerivAt t (fderiv ℂ g z) z := by
  obtain ⟨b,hb⟩ := Coframe.basis hg hs
  have he (i) : r z (A.fiberCol (u z) (a i)) = b i := (hp i).trans (hb i).symm
  have hi : LinearIndependent ℂ (fun i ↦ r z (A.fiberCol (u z) (a i))) := by
    rw [funext he]
    exact b.linearIndependent
  have ha := A.detSection_ne_of_independent (u z) (r z) hi
  let t := fun y i ↦ (u y).eval (A.detSection (Function.update a i k)) / (u y).eval (A.detSection a)
  refine ⟨ha,funext (Fintype.linearIndependent_iff.mp hi (t z)
    ((A.read_exchange _ (r z) ha k).symm.trans hk)),?_⟩
  have ht : AnalyticAt ℂ t z := analyticAt_pi_iff.mpr fun i ↦
    analyticAt_eval_ratio (A.reg a) (A.reg _) hu ha
  have hd : fderiv ℂ g z = fderiv ℂ t z := by
    ext ξ i
    have h := A.read_zero_jet hu r hi hc k hk hj.differentiableAt ξ
    rw [hj.fderiv, Coframe.probe_jet hg] at h
    simp only [he, ← hb] at h
    have h' : ∑ j, (fderiv ℂ g z ξ j) • b j =
        ∑ j, (fderiv ℂ (fun y ↦ t y j) z ξ) • b j := h
    have he' := congrArg (b.coord i) h'
    simp only [map_sum, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      fderiv_apply ht.differentiableAt] at he'
    exact he'
  rw [hd]
  exact ht.differentiableAt.hasFDerivAt

end Probe

variable {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (D : Block T.X (dim T.X) m) {b : Fin (dim T.X) → Fin m}
    {v : Cn (dim T.X) → T.ratPt} {w : Cn (dim T.X)}

/-- Transversality of one reduced column suffices for bigness of the determinant
line. No identification of a full flag, Higgs grading or kernel is required. -/
theorem big_of_transverse_column {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (hv : HolAt v w) (r : ∀ y, D.fiber (v y).val →ₗ[ℂ] W)
    (hi : LinearIndependent ℂ (fun i ↦ r w (D.fiberCol (v w).val (b i))))
    (hc : ∀ i, ContinuousAt (fun y ↦ r y (D.fiberCol (v y).val (b i))) w)
    (k : Fin m) (hk : r w (D.fiberCol (v w).val k) = 0)
    (hd : Function.Injective (fderiv ℂ (fun y ↦ r y (D.fiberCol (v y).val k)) w)) :
    Big D.line := by
  apply D.big_of_exchange_kernel hv (D.detSection_ne_of_independent _ (r w) hi)
  intro ξ hξ
  apply hd
  rw [map_zero]
  by_cases hf : DifferentiableAt ℂ (fun y ↦ r y (D.fiberCol (v y).val k)) w
  · rw [D.read_zero_jet (u := fun y ↦ (v y).val) (regAt_subtype_val.comp hv) r hi hc k hk hf]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hξ i k, zero_smul]
  · rw [fderiv_zero_of_not_differentiableAt hf]; rfl

end Higgs.Plucker.Block

namespace Higgs.Plucker
variable {T : SchFT ℂ} [IsIntegral T.X] {D : Set T.X} {H : T.X.Line}
    {v : Cn (dim T.X) → T.ratPt} {w : Cn (dim T.X)} {g : Cn (dim T.X) → Cn (dim T.X)}

/-- An honest block of `n+1` twisted logarithmic forms, not necessarily factored
through a Higgs contraction. A probe, if realized, is the last column. -/
def logBlock (hD : SNC T.π D)
    (σ : Fin (dim T.X + 1) → H.toMod.Hom (logCotangent T.π D)) :
    Block T.X (dim T.X) (dim T.X + 1) where
  N := logCotangent T.π D
  rank := (sncn_of_dim hD).logCot
  L := H
  col := σ

/-- Only a zero-jet of the frame and a one-jet of the last form are prescribed.
The actual twisted algebraic forms and the fibre readings are still inputs. -/
def RealizesProbe (hD : SNC T.π D) (H : T.X.Line) (v : Cn (dim T.X) → T.ratPt)
    (w : Cn (dim T.X)) (g : Cn (dim T.X) → Cn (dim T.X)) : Prop :=
  ∃ σ : Fin (dim T.X + 1) → H.toMod.Hom (logCotangent T.π D),
    let A := logBlock hD σ
    ∃ r : ∀ y, A.fiber (v y).val →ₗ[ℂ] StrongDual ℂ (Cn (dim T.X)),
      (∀ i : Fin (dim T.X), r w (A.fiberCol (v w).val i.castSucc) = Coframe.form g i w) ∧
      (∀ i : Fin (dim T.X), ContinuousAt (fun y ↦ r y (A.fiberCol (v y).val i.castSucc)) w) ∧
      r w (A.fiberCol (v w).val (Fin.last _)) = 0 ∧
      HasFDerivAt (fun y ↦ r y (A.fiberCol (v y).val (Fin.last _)))
        (fderiv ℂ (Coframe.probe g w) w) w

/-- The residual extension condition implies bigness of the *twisted* determinant,
without any hypothesis on the sign of the twist. The `n` sections used are exactly
the one-column exchanges with the last column, not an unspecified subfamily. -/
theorem RealizesProbe.big_twisted [IsProjective T.π] {hD : SNC T.π D}
    (h : RealizesProbe hD H v w g) (hv : HolAt v w) (hg : AnalyticAt ℂ g w)
    (hs : Function.Surjective (fderiv ℂ g w)) :
    Big ((logCotangent T.π D).detLine / H ^ dim T.X) := by
  obtain ⟨σ,r,hp,hc,hk,hj⟩ := h
  let A := logBlock hD σ
  let b : Fin (dim T.X) → Fin (dim T.X + 1) := Fin.castSucc
  let k := Fin.last (dim T.X)
  have hu : HolAt (fun y ↦ (v y).val) w := regAt_subtype_val.comp hv
  obtain ⟨ha,_,ht⟩ := A.exchange_jet_of_probe (a := b) hu hg hs r hp hc k hk hj
  have := IsProjective.isProper T.π
  refine big_from_chart T.π A.line 1 Nat.one_pos (A.detSection b) (by rw [pow_one]; exact A.reg b)
    (fun i ↦ A.detSection (Function.update b i k)) (fun i ↦ by rw [pow_one]; exact A.reg _)
    (fun y ↦ (v y).val) w ?_ ?_ ?_
  · filter_upwards [eventually_eval_ne (A.reg b) hu.continuousAt ha] with y hy
    exact ⟨(v y).property,hy⟩
  · exact analyticAt_pi_iff.mpr fun _ ↦ analyticAt_eval_ratio (A.reg b) (A.reg _) hu ha
  · rw [ht.fderiv]
    exact hs

/-- A single nonnegative twist suffices when the local first jet can be realized.
No assertion of algebraic extension is made here. -/
theorem RealizesProbe.big_log [IsProjective T.π] {hD : SNC T.π D}
    (h : RealizesProbe hD H v w g) (hv : HolAt v w) (hg : AnalyticAt ℂ g w)
    (hs : Function.Surjective (fderiv ℂ g w)) (hH : QEff H) : Big (logCanonical T.π D) := by
  apply (sncn_of_dim hD).logCanonical_iso.big_iff.mpr
  simpa only [div_mul_cancel] using (h.big_twisted hv hg hs).mul_qEff (hH.pow (dim T.X))

end Higgs.Plucker

namespace Higgs.Plucker

/-! ### The local polarized metric of the moving Plücker frame

The following calculations are in a graph hood. We use the original, possibly
indefinite polarization and normalize the determinant by its central value.
The chart is recentered at the point of differentiation.
-/

open scoped ComplexConjugate
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
  Q478.Twelve.PolarizedCurvature
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V} {B Q : Flag M}
    {F : E → Flag M} {x : E}

private theorem grade_after_step (B : Flag M) (p : ℤ) (v : V) :
    B.Q p (B.P p v) = B.Q p v := by
  have h : B.P (p+1) (B.P p v) = B.P (p+1) v := by
    apply M.ext_right
    intro w
    rw [← B.P_symm, B.h_P _ (B.pos.anti (show p ≤ p + 1 by omega) (B.P_mem _ _)), B.P_symm]
  simp only [Flag.Q, sub_apply, B.P_P, h]

/-- On a centred graph chart the derivative is exactly the source block
of the lowering operator, as a map on the whole ambient space. -/
theorem graph_derivative_block (h : Horizontal (fun y ↦ (F y).fil) x) (p : ℤ) (u : E) :
    (fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u).toLinearMap =
      block (F x) p (lowering F x u) := by
  apply LinearMap.ext
  intro v
  have hx := (F x).mem_hood
  have he := lowering_section h (h.section_graph hx p v) u
  rw [Flag.graph_self, grade_after_step] at he
  change (fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u) v =
    lowering F x u ((F x).Q p v)
  rw [h.fderiv_graph_apply hx, he, Flag.Q, sub_apply,
    (F x).P_eq (h.fderiv_graph_mem hx p v u), sub_add_cancel, h.P_fderiv_graph hx, sub_zero]

/-- Gram matrix of the actual moving basis, not of a formal system of sections. -/
def graphGram (B Q : Flag M) (p : ℤ) : Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  Matrix.of fun i j ↦ M.h (graphFrame B Q p i) (graphFrame B Q p j)

/-- Nondegeneracy on a step uses the polarized flag, not positivity of the
original Hermitian form on the whole of `V`. This includes the empty basis. -/
theorem graphGram_det_ne (h : Q ∈ B.hood) (p : ℤ) : (graphGram B Q p).det ≠ 0 := by
  let b := (finBasis ℂ (B.fil p)).map (graphEquiv h p)
  have he (c : Fin (stepRank B p) → ℂ) (i : Fin (stepRank B p)) :
      (graphGram B Q p).mulVec c i = M.h (b i) (b.equivFun.symm c) := by
    rw [b.equivFun_symm_apply]
    change (∑ j, M.h (b i) (b j) * c j) = _
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul,
      mul_comm]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro c d hcd
  apply b.equivFun.symm.injective
  apply Subtype.ext
  apply Q.eq_of_h (Subtype.property _) (Subtype.property _)
  intro w hw
  have hl : (M.h (b.equivFun.symm c)).comp (Q.fil p).subtype =
      (M.h (b.equivFun.symm d)).comp (Q.fil p).subtype := by
    apply b.ext
    intro i
    exact M.symm_iff.mp ((he c i).symm.trans ((congrFun hcd i).trans (he d i)))
  exact M.symm_iff.mp (DFunLike.congr_fun hl ⟨w,hw⟩)

/-- Matrix of the orthogonal compression in the fixed central basis. -/
def stepMatrix (B : Flag M) (p : ℤ) :
    Op V →ₗ[ℂ] Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  let b := finBasis ℂ (B.fil p)
  let π := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  { toFun R := LinearMap.toMatrix b b (π.comp (R.toLinearMap.comp (B.fil p).subtype))
    map_add' R S := by simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp,
      LinearMap.comp_add, map_add]
    map_smul' t R := by simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp,
      LinearMap.comp_smul, map_smul, RingHom.id_apply] }

theorem stepMatrix_trace (B : Flag M) (p : ℤ) (R : Op V) :
    (stepMatrix B p R).trace = stepTrace B R.toLinearMap p := by
  let b := finBasis ℂ (B.fil p)
  let π := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  change (LinearMap.toMatrix b b (π.comp (R.toLinearMap.comp (B.fil p).subtype))).trace = _
  rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_comp_comm']
  rfl

private theorem gram_stepMatrix (B : Flag M) (p : ℤ) (R : Op V) (i j : Fin (stepRank B p)) :
    (graphGram B B p * stepMatrix B p R) i j =
      M.h (finBasis ℂ (B.fil p) i) (R (finBasis ℂ (B.fil p) j)) := by
  let b := finBasis ℂ (B.fil p)
  let w : B.fil p := ⟨B.P p (R (b j)), B.P_mem _ _⟩
  have he (k : Fin (stepRank B p)) : graphFrame B B p k = b k := by
    rw [graphFrame, Flag.graph_self]; exact B.P_eq (b k).property
  rw [Matrix.mul_apply]
  simp only [graphGram, Matrix.of_apply, he]
  have hm (k : Fin (stepRank B p)) : stepMatrix B p R k j = b.repr w k :=
    LinearMap.toMatrix_apply b b
      (((B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)).comp
        (R.toLinearMap.comp (B.fil p).subtype)) k j
  simp only [hm]
  change (∑ k, M.h (b i) (b k) * b.repr w k) = M.h (b i) (R (b j))
  have hs := congrArg ((M.h (b i)).comp (B.fil p).subtype) (b.sum_repr w)
  simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul] at hs
  exact (Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)).trans (hs.trans (B.h_P _ (b i).property))

/-- In graph gauge the linear cross terms vanish *exactly*. Thus a scaled
normal displacement gives a perturbation of the Gram matrix of order `|t|²`. -/
theorem graphGram_factor (h : Q ∈ B.hood) (p : ℤ) (t : ℂ) (R : Op V)
    (hr : B.graph Q p - B.P p = t • R) :
    graphGram B Q p = graphGram B B p *
      (1 + (conj t * t) • stepMatrix B p (M.adjoint R * R)) := by
  let b := finBasis ℂ (B.fil p)
  have hb (i : Fin (stepRank B p)) : graphFrame B B p i = b i := by
    rw [graphFrame, Flag.graph_self]; exact B.P_eq (b i).property
  have he (i : Fin (stepRank B p)) : graphFrame B Q p i = (b i : V) + t • R (b i) := by
    have hh := DFunLike.congr_fun hr (b i : V)
    rw [sub_apply, B.P_eq (b i).property, smul_apply] at hh
    exact (sub_eq_iff_eq_add'.mp hh)
  have ho (i j : Fin (stepRank B p)) : M.h (b i) (t • R (b j)) = 0 := by
    rw [← B.h_P _ (b i).property, ← sub_eq_iff_eq_add'.mpr (he j)]
    change M.h (b i) (B.P p (B.graph Q p (b j) - (b j : V))) = 0
    rw [map_sub, Flag.P_graph h, sub_self, map_zero]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, gram_stepMatrix]
  change M.h (graphFrame B Q p i) (graphFrame B Q p j) =
    M.h (graphFrame B B p i) (graphFrame B B p j) + (conj t * t) • M.h (b i) (M.adjoint R (R (b j)))
  have ha : M.h (b i) (M.adjoint R (R (b j))) = M.h (R (b i)) (R (b j)) :=
    M.symm_iff.mp (M.adjoint_h R (R (b j)) (b i))
  rw [he, he, hb, hb, ha]
  simp only [map_add, LinearMap.add_apply, ho, M.symm.eq_iff.mp (ho j i), add_zero, zero_add]
  simp [mul_assoc, mul_left_comm]

private theorem radial_ne {t : ℂ} (ht : t ≠ 0) : conj t * t ≠ 0 :=
  mul_ne_zero (by simpa using ht) ht

private theorem radial_zero : Tendsto (fun t : ℂ ↦ conj t * t) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ((Complex.continuous_conj.tendsto (0 : ℂ)).comp ht).mul ht

private theorem radial_value {g : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun t ↦ (g t - 1) / (conj t * t)) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto g (𝓝[≠] 0) (𝓝 1) := by
  have hh := (h.mul radial_zero).add (tendsto_const_nhds (x := (1 : ℂ)))
  rw [mul_zero, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (congrArg (· + 1) (div_mul_cancel₀ _ (radial_ne ht))).trans (sub_add_cancel _ _)

private theorem radial_product {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (fun t ↦ (g i t - 1) / (conj t * t)) (𝓝[≠] 0) (𝓝 (a i))) :
    Tendsto (fun t ↦ ((∏ i ∈ s, g i t) - 1) / (conj t * t)) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have ht := hi'.add ((radial_value hi').mul hs)
    rw [one_mul] at ht
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ht.congr (fun _ ↦ by ring)

/-- Analytic determinant expansion with a *varying* matrix in the quadratic
term. In a nonidentity permutation at least two off-diagonal factors vanish
at the origin; after cancelling one, the other still tends to zero. -/
private theorem radial_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) (L : Matrix ι ι ℂ)
    (ha : ∀ i j, Tendsto (fun t ↦ A t i j) (𝓝[≠] 0) (𝓝 (L i j))) :
    Tendsto (fun t ↦ ((1 + (conj t * t) • A t).det - 1) / (conj t * t))
      (𝓝[≠] 0) (𝓝 L.trace) := by
  let I := (1 : Matrix ι ι ℂ)
  let G := fun t : ℂ ↦ I + (conj t * t) • A t
  have hg (i j) : Tendsto (fun t ↦ G t i j) (𝓝[≠] 0) (𝓝 (I i j)) := by
    simpa only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero] using
      (tendsto_const_nhds (x := I i j)).add (radial_zero.mul (ha i j))
  let k (σ : Equiv.Perm ι) : ℂ := if σ = 1 then L.trace else 0
  have hs (σ : Equiv.Perm ι) : Tendsto
      (fun t ↦ ((∏ i, G t (σ i) i) - ∏ i, I (σ i) i) / (conj t * t)) (𝓝[≠] 0) (𝓝 (k σ)) := by
    by_cases hσ : σ = 1
    · subst σ
      simp only [Equiv.Perm.one_apply, k, ite_true]
      have hi : ∏ i, I i i = 1 := by simp [I]
      rw [hi]
      apply radial_product Finset.univ (fun i t ↦ G t i i) (fun i ↦ L i i)
      intro i _
      refine (ha i i).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [G, I, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        add_sub_cancel_left, mul_div_cancel_left₀ _ (radial_ne ht)]
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hi' : σ (σ i) ≠ σ i := fun he ↦ hi (σ.injective he)
    have hz : I (σ i) i = 0 := Matrix.one_apply_ne hi
    have hz' : I (σ (σ i)) (σ i) = 0 := Matrix.one_apply_ne hi'
    have hp := tendsto_finsetProd (f := fun j t ↦ G t (σ j) j) (a := fun j ↦ I (σ j) j)
      (Finset.univ.erase i) (fun j _ ↦ hg (σ j) j)
    rw [Finset.prod_eq_zero (f := fun j ↦ I (σ j) j) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩) hz'] at hp
    have ht := hp.mul (ha (σ i) i)
    rw [zero_mul] at ht
    simp only [k, ite_eq_right hσ, Finset.prod_eq_zero (f := fun j ↦ I (σ j) j) (Finset.mem_univ i) hz, sub_zero]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [← Finset.prod_erase_mul _ (fun j ↦ G t (σ j) j) (Finset.mem_univ i)]
    have he : G t (σ i) i = conj t * t * A t (σ i) i := by
      simp only [G, Matrix.add_apply, hz, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [he, mul_div_assoc, mul_div_cancel_left₀ _ (radial_ne ht')]
  let sign (σ : Equiv.Perm ι) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hh := tendsto_finsetSum (f := fun σ t ↦ sign σ *
    (((∏ i, G t (σ i) i) - ∏ i, I (σ i) i) / (conj t * t)))
    (a := fun σ ↦ sign σ * k σ) Finset.univ
    (fun σ _ ↦ (tendsto_const_nhds (x := sign σ)).mul (hs σ))
  have hk : ∑ σ, sign σ * k σ = L.trace := by simp [k, sign, mul_ite]
  rw [hk] at hh
  have hi : I.det = 1 := Matrix.det_one
  change Tendsto (fun t ↦ ((G t).det - 1) / (conj t * t)) _ _
  simp only [← hi, Matrix.det_apply', ← Finset.sum_sub_distrib, Finset.sum_div, ← mul_sub,
    mul_div_assoc]
  exact hh

/-- Normalized polarized squared-length ratio on a single Plücker line.
Only its absolute value is used to define the real potential. -/
def stepGramRatio (B Q : Flag M) (p : ℤ) : ℂ :=
  (graphGram B Q p).det / (graphGram B B p).det

/-- The quadratic variation is the trace of the compression of the adjoint
square. This calculation uses neither an algebraic comparison nor a choice
of basis varying independently of the graph operator. -/
theorem stepGramRatio_limit (h : Horizontal (fun y ↦ (F y).fil) x) (p : ℤ) (u : E) :
    Tendsto (fun t : ℂ ↦ (stepGramRatio (F x) (F (x + t • u)) p - 1) / (conj t * t))
      (𝓝[≠] 0) (𝓝 (-stepTrace (F x) (bracket M (lowering F x u) (lowering F x u)) p)) := by
  let D := fderiv ℂ (fun y ↦ (F x).graph (F y) p) x u
  let R := fun t : ℂ ↦ t⁻¹ • ((F x).graph (F (x + t • u)) p - (F x).P p)
  have hr : Tendsto R (𝓝[≠] 0) (𝓝 D) := by
    have hd := (h.analyticAt_graph (F x).mem_hood p).differentiableAt.hasFDerivAt
    simpa only [Flag.graph_self, R, D] using (hd.hasLineDerivAt u).tendsto_slope_zero
  have ha := ((M.adjoint.continuous.tendsto D).comp hr).mul hr
  have hl := radial_det (fun t ↦ stepMatrix (F x) p (M.adjoint (R t) * R t))
    (stepMatrix (F x) p (M.adjoint D * D)) (fun i j ↦
      (((stepMatrix (F x) p).continuous_of_finiteDimensional.matrix_elem i j).tendsto _).comp ha)
  have hd : D.toLinearMap = block (F x) p (lowering F x u) := graph_derivative_block h p u
  have hdp : D.toLinearMap.comp ((F x).P p).toLinearMap = D.toLinearMap := by
    rw [hd]
    exact LinearMap.ext fun v ↦ congrArg (lowering F x u) (grade_after_step (F x) p v)
  have he : (stepMatrix (F x) p (M.adjoint D * D)).trace =
      -stepTrace (F x) (bracket M (lowering F x u) (lowering F x u)) p := by
    rw [stepMatrix_trace, stepTrace_bracket _ _ (lowering_degree F x u), neg_neg, ← hd]
    change LinearMap.trace ℂ V (((adj M D.toLinearMap).comp D.toLinearMap).comp
      ((F x).P p).toLinearMap) = _
    rw [LinearMap.comp_assoc, hdp]
    rfl
  rw [he] at hl
  have hu : Tendsto (fun t : ℂ ↦ x + t • u) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℂ ↦ x + t • u) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (h.continuousAt.tendsto.comp hu).eventually
    (F x).hood_mem_nhds] with t ht hq
  have he' : (F x).graph (F (x + t • u)) p - (F x).P p = t • R t :=
    (smul_inv_smul₀ (show t ≠ 0 from ht) _).symm
  change F (x + t • u) ∈ (F x).hood at hq
  rw [stepGramRatio, graphGram_factor hq p t (R t) he', Matrix.det_mul,
    mul_div_cancel_left₀ _ (graphGram_det_ne (F x).mem_hood p)]

/-- Product over the recorded filtration steps, including repeated steps.
This is defined entirely from the two flags and the fixed polarization. -/
def gramRatio (B Q : Flag M) : ℂ := ∏ p ∈ M.steps, stepGramRatio B Q p

theorem gramRatio_ne (h : Q ∈ B.hood) : gramRatio B Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ div_ne_zero (graphGram_det_ne h p)
    (graphGram_det_ne B.mem_hood p)

@[simp] theorem gramRatio_self (B : Flag M) : gramRatio B B = 1 :=
  Finset.prod_eq_one (fun p _ ↦ div_self (graphGram_det_ne B.mem_hood p))

/-- The negative logarithm of the absolute product of normalized Gram
determinants. Its value at the centre is zero. -/
def graphPotential (B Q : Flag M) : ℝ := -Real.log ‖gramRatio B Q‖

@[simp] theorem graphPotential_self (B : Flag M) : graphPotential B B = 0 := by
  simp [graphPotential]

private theorem radial_log {g : ℂ → ℂ} {a : ℂ}
    (h : Tendsto (fun t ↦ (g t - 1) / (conj t * t)) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun t ↦ -Real.log ‖g t‖ / ‖t‖ ^ 2) (𝓝[≠] 0) (𝓝 (-a).re) := by
  have hd := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hc := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp (radial_value h)
  rw [dslope_same, hd.deriv, inv_one] at hc
  have hl := (h.mul hc).neg
  rw [mul_one] at hl
  refine ((Complex.continuous_re.tendsto _).comp hl).congr ?_
  intro t
  have hs := sub_smul_dslope Complex.log 1 (g t)
  rw [smul_eq_mul, Complex.log_one, sub_zero] at hs
  change (-((g t - 1) / (conj t * t) * dslope Complex.log 1 (g t))).re = _
  rw [div_mul_eq_mul_div, hs, ← Complex.normSq_eq_conj_mul_self, Complex.neg_re,
    Complex.div_ofReal_re, Complex.log_re, Complex.sq_norm, neg_div]

/-- The recentered local Gram potential has a second-order limit along
*complex* lines. The constant is the polarized Griffiths trace; `u` need
not be an immersive direction. -/
theorem graphPotential_limit (h : Horizontal (fun y ↦ (F y).fil) x) (u : E) :
    Tendsto (fun t : ℂ ↦ graphPotential (F x) (F (x + t • u)) / ‖t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (-pair M (lowering F x u) (lowering F x u)).re) := by
  have hp := radial_product M.steps (fun p t ↦ stepGramRatio (F x) (F (x + t • u)) p)
    (fun p ↦ -stepTrace (F x) (bracket M (lowering F x u) (lowering F x u)) p)
    (fun p _ ↦ stepGramRatio_limit h p u)
  rw [Finset.sum_neg_distrib, sum_stepTrace_bracket _ _ (lowering_degree F x u), neg_neg] at hp
  exact radial_log hp

/-- Positivity holds precisely outside the kernel of the period differential.
The limit on the left uses only flags and the polarization, not `lowering`. -/
theorem graphPotential_positive_iff (h : Horizontal (fun y ↦ (F y).fil) x) (u : E) :
    (∃ a : ℝ, 0 < a ∧ Tendsto (fun t : ℂ ↦ graphPotential (F x) (F (x + t • u)) / ‖t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 a)) ↔ u ∉ invisible (fun y ↦ (F y).fil) x := by
  rw [← lowering_ker h, LinearMap.mem_ker]
  constructor
  · rintro ⟨a,ha,hl⟩ hu
    have he := tendsto_nhds_unique hl (graphPotential_limit h u)
    rw [hu, Q478.Twelve.CentralPolarization.pair, LinearMap.comp_zero, map_zero, neg_zero, Complex.zero_re] at he
    exact ha.ne' he
  · intro hu
    refine ⟨_,?_,graphPotential_limit h u⟩
    have hp := pair_pos (F := F x) (d := -1) (T := lowering F x u) (lowering_degree F x u) hu
    have hs : sg (-1) = -1 := by norm_num [sg]
    simpa [hs] using hp

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.sm FinitePatch.irr FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- At arbitrarily close points the *same* local representative has both
an immersive tuple of single-column exchanges and a strictly positive
quadratic Gram potential in every nonzero tangent direction. The graph
basis for the potential is centred at `z`, not at the possibly ramified
original point `x`. No extension across the boundary is asserted. -/
theorem exists_positive_plucker_frame (x : P.O.ratPt) :
    let b := finBasis ℂ V
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B (finrank ℂ V))
        (e : Analytic.Chart P.O.ratPt (Cn n)) (s : Fin n → Exchange a),
      ChartHorizontal D.W D.flag ∧ x ∈ e.source ∧ D.coordinate b x a ≠ 0 ∧
      ∃ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
        let g := fun w i ↦ D.coordinate b (e.symm w) (s i).index / D.coordinate b (e.symm w) a
        let q := D.flag ∘ e.symm
        AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) ∧
        ∀ u : Cn n, u ≠ 0 → ∃ c : ℝ, 0 < c ∧
          Tendsto (fun t : ℂ ↦ graphPotential (q z) (q (z + t • u)) / ‖t‖ ^ 2)
            (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨B,D,a,e,s,hh,hx,ha,hf⟩ := F.exists_fixed_immersive_exchange x (finBasis ℂ V)
  refine ⟨B,D,a,e,s,hh,hx,ha,hf.mono ?_⟩
  rintro z ⟨hz,hw,hn,hi,hg⟩
  refine ⟨hz,hw,hn,hg.1,hg.2,fun u hu ↦ ?_⟩
  apply (graphPotential_positive_iff (hh e z hz hw) u).mpr
  rw [hi, Submodule.mem_bot]
  exact hu

end SelectedFrame

namespace Higgs.Plucker

/-! ### Change of graph frame and the fixed-chart Griffiths potential

The two centres need not coincide or even lie in one another's graph hoods.
The change matrix uses a fixed central projection, so its entries are
holomorphic in the moving flag. We allow a fixed linear change of marking;
ordinary changes of graph chart are the identity-marking case.
-/

open scoped ComplexConjugate
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V} {B Q : Flag M}
    {F : E → Flag M} {x : E}

section Marked
-- The two stabilizer commutants are generally *different* normed subspaces.
-- They need not share an ambient chart or even the same polarization model.
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
    {N : Model W} {N' : Model W'} {C R : Flag N} {K S : Flag N'}
    {e : V ≃ₗ[ℂ] W} {d : W ≃ₗ[ℂ] W'} {m : ℕ}

abbrev SameStepRanks (B : Flag M) (C : Flag N) : Prop := ∀ p, stepRank B p = stepRank C p

/-- Transport of filtration subspaces, independent of the polarizing form. -/
def Carries (e : V ≃ₗ[ℂ] W) (Q : Flag M) (R : Flag N) : Prop :=
  ∀ p v, e v ∈ R.fil p ↔ v ∈ Q.fil p

omit [FiniteDimensional ℂ V] in
theorem Carries.refl (Q : Flag M) : Carries (LinearEquiv.refl ℂ V) Q Q := fun _ _ ↦ Iff.rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] in
theorem Carries.trans (he : Carries e Q R) (hd : Carries d R S) : Carries (e.trans d) Q S :=
  fun p v ↦ (hd p (e v)).trans (he p v)

theorem Carries.centerRanks (he : Carries e Q R) (hb : Q ∈ B.hood) (hc : R ∈ C.hood) :
    SameStepRanks B C := by
  intro p
  have hm : (Q.fil p).map e.toLinearMap = R.fil p := by
    apply Submodule.ext
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, he]
  exact (stepRank_eq hb p).symm.trans ((e.ofSubmodules _ _ hm).finrank_eq.trans (stepRank_eq hc p))

/-- Orthogonal projections intertwine even when `e` is not an isometry of the
norm used to define graph neighbourhoods. -/
theorem Carries.projection (he : Carries e Q R) (iso : ∀ u v, N.h (e u) (e v) = M.h u v)
    (p : ℤ) (v : V) : R.P p (e v) = e (Q.P p v) := by
  refine R.eq_of_h (R.P_mem _ _) ((he p _).mpr (Q.P_mem ..)) ?_
  intro w hw
  rw [R.h_P _ hw]
  obtain ⟨u,rfl⟩ := e.surjective w
  rw [iso, iso, Q.h_P _ ((he p u).mp hw)]

/-- Columns of the transported frame in the target graph basis. This formula
only uses the source flag as a variable, not a choice of the target lift. -/
def markedChange (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (Q : Flag M) (p : ℤ) :
    Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  let π := (C.P p).toLinearMap.codRestrict (C.fil p) (C.P_mem p)
  Matrix.of fun i j ↦ (finBasis ℂ (C.fil p)).coord (finCongr (h p) i) (π (e (graphFrame B Q p j)))

theorem markedChange_expansion (h : SameStepRanks B C) (he : Carries e Q R) (hc : R ∈ C.hood)
    (p : ℤ) (j : Fin (stepRank B p)) :
    ∑ i, markedChange e h Q p i j • graphFrame C R p (finCongr (h p) i) = e (graphFrame B Q p j) := by
  let b := finBasis ℂ (C.fil p)
  let v := e (graphFrame B Q p j)
  let w : C.fil p := ⟨C.P p v, C.P_mem p v⟩
  let a : C.fil p →ₗ[ℂ] W := (C.graph R p).toLinearMap.comp (C.fil p).subtype
  change (∑ i, b.repr w (finCongr (h p) i) • a (b (finCongr (h p) i))) = v
  rw [(finCongr (h p)).sum_comp (fun i ↦ b.repr w i • a (b i))]
  simp only [← map_smul, ← map_sum, b.sum_repr]
  exact congrArg Subtype.val ((graphEquiv hc p).apply_symm_apply
    ⟨v, (he p _).mpr (B.graph_mem Q p (finBasis ℂ (B.fil p) j))⟩)

theorem hol_markedChange_det (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (hb : Q ∈ B.hood)
    {p : ℤ} (hp : p ∈ M.steps) : HolAt (fun T ↦ (markedChange e h T p).det) Q := by
  let π := (C.P p).toLinearMap.codRestrict (C.fil p) (C.P_mem p)
  simp only [Matrix.det_apply']
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  intro i _
  exact hol_graph_entry hb hp i
    (((finBasis ℂ (C.fil p)).coord (finCongr (h p) (σ i))).comp (π.comp e.toLinearMap))

/-- In transported ambient coordinates the actual minors, not only their
projective classes, differ by the same explicitly computed determinant. -/
theorem minor_marked_change (b : Basis (Fin m) ℂ V) (h : SameStepRanks B C)
    (he : Carries e Q R) (hc : R ∈ C.hood) (p : ℤ) (k : Fin (stepRank B p) → Fin m) :
    minor b (graphFrame B Q p) k = (markedChange e h Q p).det *
      minor (b.map e) (graphFrame C R p) (k ∘ (finCongr (h p)).symm) := by
  let f := finCongr (h p)
  let L := Matrix.of fun i j ↦ b.coord (k j) (graphFrame B Q p i)
  let N := Matrix.of fun i j ↦ (b.map e).coord (k (f.symm j)) (graphFrame C R p i)
  have hm : L = (markedChange e h Q p).transpose * N.submatrix f f := by
    ext i j
    have hv (v : V) : b.coord (k j) v = (b.map e).coord (k j) (e v) := by
      simp only [Basis.coord_apply, Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]
    change b.coord (k j) (graphFrame B Q p i) = _
    rw [hv, ← markedChange_expansion h he hc p i, Matrix.mul_apply]
    simp only [N, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, map_sum, map_smul, smul_eq_mul, f]
  change L.det = (markedChange e h Q p).det * N.det
  rw [hm, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]

/-- Even without polarization, the transition is invertible on an overlap. -/
theorem markedChange_det_ne (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (p : ℤ) : (markedChange e h Q p).det ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_minor (finBasis ℂ V) (graphFrame_basis hb p).1
  rw [minor_marked_change _ h he hc] at ha
  exact (mul_ne_zero_iff.mp ha).1

/-- Composable changes, not independently chosen translates, obey the strict
cocycle. In particular this does not discard stabilizer phases. -/
theorem markedChange_det_cocycle (h : SameStepRanks B C) (k : SameStepRanks C K)
    (l : SameStepRanks B K) (he : Carries e Q R) (hd : Carries d R S)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (hk : S ∈ K.hood) (p : ℤ) :
    (markedChange e h Q p).det * (markedChange d k R p).det =
      (markedChange (e.trans d) l Q p).det := by
  let b := finBasis ℂ V
  obtain ⟨a,ha⟩ := exists_minor b (graphFrame_basis hb p).1
  have h₁ := minor_marked_change b h he hc p a
  have h₂ := minor_marked_change b l (he.trans hd) hk p a
  have hi : (a ∘ (finCongr (h p)).symm) ∘ (finCongr (k p)).symm =
      a ∘ (finCongr (l p)).symm := by
    funext i
    exact congrArg a (Fin.ext rfl)
  have hm : (b.map e).map d = b.map (e.trans d) := by
    ext i
    simp only [Basis.map_apply, LinearEquiv.trans_apply]
  rw [minor_marked_change _ k hd hk, hm, hi, ← mul_assoc] at h₁
  rw [h₂] at ha
  exact mul_right_cancel₀ (mul_ne_zero_iff.mp ha).2 (h₁.symm.trans h₂)

/-- Gram congruence for the two *different* moving flags. -/
theorem graphGram_marked (h : SameStepRanks B C) (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (hc : R ∈ C.hood) (p : ℤ) :
    let A := markedChange e h Q p
    let f := finCongr (h p)
    graphGram B Q p = A.conjTranspose * (graphGram C R p).submatrix f f * A := by
  let f := finCongr (h p)
  let A := markedChange e h Q p
  have hm (i j : Fin (stepRank B p)) :
      (A.conjTranspose * (graphGram C R p).submatrix f f) i j =
        N.h (e (graphFrame B Q p i)) (graphFrame C R p (f j)) := by
    rw [Matrix.mul_apply, ← markedChange_expansion h he hc p i]
    simp [graphGram, Matrix.conjTranspose_apply, A, f]
  ext i j
  rw [Matrix.mul_apply]
  change M.h (graphFrame B Q p i) (graphFrame B Q p j) =
    ∑ k, (A.conjTranspose * (graphGram C R p).submatrix f f) i k * A k j
  rw [← iso, ← markedChange_expansion h he hc p j]
  simp only [hm, map_sum, map_smul, smul_eq_mul, A, f, mul_comm]

theorem graphGram_det_marked (h : SameStepRanks B C) (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (hc : R ∈ C.hood) (p : ℤ) :
    (graphGram B Q p).det = conj (markedChange e h Q p).det * (graphGram C R p).det *
      (markedChange e h Q p).det := by
  rw [graphGram_marked h he iso hc p, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_submatrix_equiv_self, Complex.star_def]

/-- Product over *all* steps of the filtration, including repetitions. In
contrast, the coordinate system `System.Index` only sees strict jumps. -/
def markedDet (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (Q : Flag M) : ℂ :=
  ∏ p ∈ M.steps, (markedChange e h Q p).det

theorem hol_markedDet (e : V ≃ₗ[ℂ] W) (h : SameStepRanks B C) (hb : Q ∈ B.hood) :
    HolAt (markedDet e h) Q :=
  RegAt.prod (f := fun p T ↦ (markedChange e h T p).det)
    (fun _ hp ↦ hol_markedChange_det e h hb hp)

theorem markedDet_ne (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) : markedDet e h Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ markedChange_det_ne h he hb hc p

theorem markedDet_comp (h : SameStepRanks B C) (k : SameStepRanks C K) (l : SameStepRanks B K)
    (steps : M.steps = N.steps) (he : Carries e Q R) (hd : Carries d R S)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (hk : S ∈ K.hood) :
    markedDet e h Q * markedDet d k R = markedDet (e.trans d) l Q := by
  unfold markedDet
  rw [← steps, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ markedChange_det_cocycle h k l he hd hb hc hk p

end Marked

variable {C R : Flag M}

theorem sameStepRanks_of_overlap (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) : SameStepRanks B C :=
  fun p ↦ (stepRank_eq hb p).symm.trans (stepRank_eq hc p)

/-- The `j`th column consists of the coordinates of the `B`-graph vector
in the `C`-graph basis. The row indices are transported along the rank equality. -/
def graphChange (h : SameStepRanks B C) (Q : Flag M) (p : ℤ) :
    Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  markedChange (LinearEquiv.refl ℂ V) h Q p

theorem graphChange_expansion (h : SameStepRanks B C) (hc : Q ∈ C.hood) (p : ℤ)
    (j : Fin (stepRank B p)) :
    ∑ i, graphChange h Q p i j • graphFrame C Q p (finCongr (h p) i) = graphFrame B Q p j :=
  markedChange_expansion h (Carries.refl Q) hc p j

theorem hol_graphChange_det (h : SameStepRanks B C) (hb : Q ∈ B.hood)
    {p : ℤ} (hp : p ∈ M.steps) : HolAt (fun R ↦ (graphChange h R p).det) Q :=
  hol_markedChange_det (LinearEquiv.refl ℂ V) h hb hp

/-- The two Gram matrices are congruent even for an indefinite polarization. -/
theorem graphGram_change (h : SameStepRanks B C) (hc : Q ∈ C.hood) (p : ℤ) :
    let A := graphChange h Q p
    let e := finCongr (h p)
    graphGram B Q p = A.conjTranspose * (graphGram C Q p).submatrix e e * A :=
  graphGram_marked h (Carries.refl Q) (fun _ _ ↦ rfl) hc p

theorem graphGram_det_change (h : SameStepRanks B C) (hc : Q ∈ C.hood) (p : ℤ) :
    (graphGram B Q p).det = conj (graphChange h Q p).det * (graphGram C Q p).det *
      (graphChange h Q p).det :=
  graphGram_det_marked h (Carries.refl Q) (fun _ _ ↦ rfl) hc p

theorem graphChange_det_ne (h : SameStepRanks B C) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) (p : ℤ) :
    (graphChange h Q p).det ≠ 0 :=
  markedChange_det_ne h (Carries.refl Q) hb hc p

/-- Holomorphic transition function of the product of the step determinants. -/
def pluckerChange (h : SameStepRanks B C) (Q : Flag M) : ℂ :=
  ∏ p ∈ M.steps, (graphChange h Q p).det

theorem hol_pluckerChange (h : SameStepRanks B C) (hb : Q ∈ B.hood) : HolAt (pluckerChange h) Q :=
  RegAt.prod (f := fun p R ↦ (graphChange h R p).det) (fun _ hp ↦ hol_graphChange_det h hb hp)

theorem pluckerChange_ne (h : SameStepRanks B C) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) :
    pluckerChange h Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ graphChange_det_ne h hb hc p

/-- This is the change of the actual Plücker minors, not just of their norms. -/
theorem minor_graph_change {m : ℕ} (b : Basis (Fin m) ℂ V) (h : SameStepRanks B C)
    (hc : Q ∈ C.hood) (p : ℤ) (k : Fin (stepRank B p) → Fin m) :
    minor b (graphFrame B Q p) k = (graphChange h Q p).det *
      minor b (graphFrame C Q p) (k ∘ (finCongr (h p)).symm) := by
  have he := minor_marked_change b h (Carries.refl Q) hc p k
  rw [show b.map (LinearEquiv.refl ℂ V) = b by ext i; rfl] at he
  exact he

/-- Triple overlaps have the exact multiplicative cocycle, including phases. -/
theorem graphChange_det_cocycle (h : SameStepRanks B C) (k : SameStepRanks C R)
    (l : SameStepRanks B R) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) (hr : Q ∈ R.hood) (p : ℤ) :
    (graphChange h Q p).det * (graphChange k Q p).det = (graphChange l Q p).det :=
  markedChange_det_cocycle h k l (Carries.refl Q) (Carries.refl Q) hb hc hr p

theorem pluckerChange_cocycle (h : SameStepRanks B C) (k : SameStepRanks C R)
    (l : SameStepRanks B R) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) (hr : Q ∈ R.hood) :
    pluckerChange h Q * pluckerChange k Q = pluckerChange l Q := by
  rw [pluckerChange, pluckerChange, pluckerChange, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ ↦ graphChange_det_cocycle h k l hb hc hr p)

/-! The product used by `System.Index` omits repeated and improper steps.
Its change of frame must therefore be calculated separately from the full
Griffiths product `pluckerChange`. -/

omit [FiniteDimensional ℂ V] in
theorem mem_jumps_iff (h : SameStepRanks B C) (p : ℤ) : p ∈ jumps B ↔ p ∈ jumps C := by
  simp only [jumps, Finset.mem_filter]
  rw [show finrank ℂ (B.fil p) = finrank ℂ (C.fil p) from h p,
    show finrank ℂ (B.fil (p-1)) = finrank ℂ (C.fil (p-1)) from h (p-1)]

def jumpEquiv (h : SameStepRanks B C) : ↥(jumps B) ≃ ↥(jumps C) where
  toFun p := ⟨p.val,(mem_jumps_iff h p.val).mp p.property⟩
  invFun p := ⟨p.val,(mem_jumps_iff h p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex an ordered tuple of minors without changing any ambient columns. -/
def jumpIndexEquiv (h : SameStepRanks B C) (m : ℕ) : System.Index B m ≃ System.Index C m where
  toFun a p := a ((jumpEquiv h).symm p) ∘ (finCongr (h p.val)).symm
  invFun a p := a (jumpEquiv h p) ∘ finCongr (h p.val)
  left_inv a := by
    funext p i
    exact congrArg (a p) (Fin.ext rfl)
  right_inv a := by
    funext p i
    exact congrArg (a p) (Fin.ext rfl)

section Marked
variable {K S : Flag M} {e d : V ≃ₗ[ℂ] V} {m : ℕ}

/-- The determinant factor appropriate to `System.Index` (strict jumps only). -/
def markedJump (e : V ≃ₗ[ℂ] V) (h : SameStepRanks B C) (Q : Flag M) : ℂ :=
  ∏ p : ↥(jumps B), (markedChange e h Q p.val).det

theorem hol_markedJump (e : V ≃ₗ[ℂ] V) (h : SameStepRanks B C) (hb : Q ∈ B.hood) :
    HolAt (markedJump e h) Q :=
  RegAt.prod (f := fun (p : ↥(jumps B)) T ↦ (markedChange e h T p.val).det)
    (fun p _ ↦ hol_markedChange_det e h hb (Finset.mem_filter.mp p.property).1)

theorem markedJump_ne (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) : markedJump e h Q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ markedChange_det_ne h he hb hc p.val

theorem markedJump_cocycle (h : SameStepRanks B C) (k : SameStepRanks C K)
    (l : SameStepRanks B K) (he : Carries e Q R) (hd : Carries d R S)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (hk : S ∈ K.hood) :
    markedJump e h Q * markedJump d k R = markedJump (e.trans d) l Q := by
  unfold markedJump
  rw [← Equiv.prod_comp (jumpEquiv h) (fun p ↦ (markedChange d k R p.val).det),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ ↦ markedChange_det_cocycle h k l he hd hb hc hk p.val)

theorem graphCoordinate_marked (b : Basis (Fin m) ℂ V) (h : SameStepRanks B C)
    (he : Carries e Q R) (hc : R ∈ C.hood) (a : System.Index B m) :
    graphCoordinate b B Q a = markedJump e h Q *
      graphCoordinate (b.map e) C R (jumpIndexEquiv h m a) := by
  unfold graphCoordinate markedJump
  rw [← Equiv.prod_comp (jumpEquiv h) (fun p ↦ minor (b.map e) (graphFrame C R p.val)
    (jumpIndexEquiv h m a p)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ ↦ minor_marked_change b h he hc p.val (a p))

/-- The normalized vector formula transforms by the marking. The formula is
total; it is a basis on the nonvanishing pivot locus by `stepFrame_basis`. -/
theorem stepFrame_marked (b : Basis (Fin m) ℂ V) (h : SameStepRanks B C)
    (he : Carries e Q R) (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (p : ℤ)
    (a : Fin (stepRank B p) → Fin m)
    (i : Fin (stepRank B p)) :
    e (stepFrame b B Q p a i) =
      stepFrame (b.map e) C R p (a ∘ (finCongr (h p)).symm) (finCongr (h p) i) := by
  let f := finCongr (h p)
  have hu := markedChange_det_ne h he hb hc p
  apply (b.map e).ext_elem
  intro j
  have hv (v : V) : (b.map e).repr (e v) j = b.repr v j := by
    simp only [Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]
  have hi : Function.update a i j ∘ f.symm = Function.update (a ∘ f.symm) (f i) j := by
    funext k
    obtain ⟨l,rfl⟩ := f.surjective k
    by_cases hl : l = i
    · subst l; simp
    · simp [hl]
  rw [hv, ← Basis.coord_apply, ← Basis.coord_apply, stepFrame, stepFrame,
    Basis.coord_equivFun_symm, Basis.coord_equivFun_symm, minor_marked_change b h he hc,
    minor_marked_change b h he hc p a, mul_div_mul_left _ _ hu, hi]

end Marked

def jumpChange (h : SameStepRanks B C) (Q : Flag M) : ℂ :=
  ∏ p : ↥(jumps B), (graphChange h Q p.val).det

theorem hol_jumpChange (h : SameStepRanks B C) (hb : Q ∈ B.hood) : HolAt (jumpChange h) Q :=
  RegAt.prod (f := fun (p : ↥(jumps B)) R ↦ (graphChange h R p.val).det)
    (fun p _ ↦ hol_graphChange_det h hb (Finset.mem_filter.mp p.property).1)

theorem jumpChange_ne (h : SameStepRanks B C) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) :
    jumpChange h Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ graphChange_det_ne h hb hc p.val

theorem jumpChange_cocycle (h : SameStepRanks B C) (k : SameStepRanks C R)
    (l : SameStepRanks B R) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) (hr : Q ∈ R.hood) :
    jumpChange h Q * jumpChange k Q = jumpChange l Q :=
  markedJump_cocycle h k l (Carries.refl Q) (Carries.refl Q) hb hc hr

/-- One and the same holomorphic scalar multiplies all coordinates indexed by
`System.Index`. This compares two graph frames of the *same* moving flag. -/
theorem graphCoordinate_change {m : ℕ} (b : Basis (Fin m) ℂ V) (h : SameStepRanks B C)
    (hc : Q ∈ C.hood) (a : System.Index B m) :
    graphCoordinate b B Q a = jumpChange h Q * graphCoordinate b C Q (jumpIndexEquiv h m a) := by
  have he := graphCoordinate_marked b h (Carries.refl Q) hc a
  rw [show b.map (LinearEquiv.refl ℂ V) = b by ext i; rfl] at he
  exact he

/-- The normalized coordinate functions agree, including their domains of
nonvanishing, without any algebraic section or prescribed evaluation. -/
theorem graphCoordinate_ratios_change {m : ℕ} (b : Basis (Fin m) ℂ V)
    (h : SameStepRanks B C) (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) (a : System.Index B m) :
    (graphCoordinate b B Q a ≠ 0 ↔ graphCoordinate b C Q (jumpIndexEquiv h m a) ≠ 0) ∧
    ∀ k, graphCoordinate b B Q k / graphCoordinate b B Q a =
      graphCoordinate b C Q (jumpIndexEquiv h m k) / graphCoordinate b C Q (jumpIndexEquiv h m a) := by
  have hn := jumpChange_ne h hb hc
  rw [graphCoordinate_change b h hc a, mul_ne_zero_iff, and_iff_right hn]
  refine ⟨Iff.rfl,fun k ↦ ?_⟩
  rw [graphCoordinate_change b h hc k, mul_div_mul_left _ _ hn]

/-- Squared length in the fixed, unnormalized graph basis. -/
def pluckerMetric (B Q : Flag M) : ℝ := ‖∏ p ∈ M.steps, (graphGram B Q p).det‖

theorem pluckerMetric_pos (hb : Q ∈ B.hood) : 0 < pluckerMetric B Q :=
  norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ graphGram_det_ne hb p)

theorem pluckerMetric_marked {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {N : Model W} {C R : Flag N} {e : V ≃ₗ[ℂ] W}
    (h : SameStepRanks B C) (steps : M.steps = N.steps) (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (hc : R ∈ C.hood) :
    pluckerMetric B Q = ‖markedDet e h Q‖ ^ 2 * pluckerMetric C R := by
  simp only [pluckerMetric, graphGram_det_marked h he iso hc, Finset.prod_mul_distrib, ← map_prod,
    norm_mul, Complex.norm_conj, markedDet, ← steps, sq]
  ring

theorem pluckerMetric_change (h : SameStepRanks B C) (hc : Q ∈ C.hood) :
    pluckerMetric B Q = ‖pluckerChange h Q‖ ^ 2 * pluckerMetric C Q :=
  pluckerMetric_marked h rfl (Carries.refl Q) (fun _ _ ↦ rfl) hc

theorem graphPotential_eq_log_metric (hb : Q ∈ B.hood) :
    graphPotential B Q = -Real.log (pluckerMetric B Q) + Real.log (pluckerMetric B B) := by
  simp only [graphPotential, gramRatio, stepGramRatio, Finset.prod_div_distrib, norm_div]
  change -Real.log (pluckerMetric B Q / pluckerMetric B B) = _
  rw [Real.log_div (pluckerMetric_pos hb).ne' (pluckerMetric_pos B.mem_hood).ne']
  ring

/-- After normalization at the new centre, the discrepancy is the real part
of a logarithm of a holomorphic unit equal to one at that centre. -/
theorem graphPotential_change (h : SameStepRanks B C) (hbc : C ∈ B.hood)
    (hb : Q ∈ B.hood) (hc : Q ∈ C.hood) :
    graphPotential B Q - graphPotential B C = graphPotential C Q -
      2 * (Complex.log (pluckerChange h Q / pluckerChange h C)).re := by
  have hq := norm_ne_zero_iff.mpr (pluckerChange_ne h hb hc)
  have hn := norm_ne_zero_iff.mpr (pluckerChange_ne h hbc C.mem_hood)
  rw [graphPotential_eq_log_metric hb, graphPotential_eq_log_metric hbc,
    graphPotential_eq_log_metric hc, pluckerMetric_change h hc, pluckerMetric_change h C.mem_hood,
    Real.log_mul (pow_ne_zero 2 hq) (pluckerMetric_pos hc).ne',
    Real.log_mul (pow_ne_zero 2 hn) (pluckerMetric_pos C.mem_hood).ne',
    Real.log_pow, Real.log_pow, Complex.log_re, norm_div, Real.log_div hq hn]
  push_cast
  ring

theorem analyticAt_pluckerChange (h : SameStepRanks B C)
    (hf : Horizontal (fun y ↦ (F y).fil) x) (hb : F x ∈ B.hood) :
    AnalyticAt ℂ (fun y ↦ pluckerChange h (F y)) x := by
  simp only [pluckerChange, Matrix.det_apply']
  apply Finset.analyticAt_fun_prod
  intro p _
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  let π := (C.P p).toLinearMap.codRestrict (C.fil p) (C.P_mem p)
  let L := ((finBasis ℂ (C.fil p)).coord (finCongr (h p) (σ i))).comp π
  let ev := ContinuousLinearMap.apply ℂ V (finBasis ℂ (B.fil p) i : V)
  exact ((L.toContinuousLinearMap.comp ev).analyticAt _).comp (hf.analyticAt_graph hb p)

/-! The four rotated evaluations kill the holomorphic and antiholomorphic
second derivatives. The factor `1/4` gives `1` on `t ↦ ‖t‖²`. -/

def leviQuotient (f : ℂ → ℝ) (t : ℂ) : ℝ :=
  (f t + f (-t) + (f (Complex.I * t) + f (-(Complex.I * t))) - 4 * f 0) / ‖t‖ ^ 2 / 4

private theorem rot_punctured (a : ℂ) (ha : a ≠ 0) :
    Tendsto (fun t ↦ a * t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hm := ht.const_mul a
    rw [mul_zero] at hm
    exact hm
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero ha ht

private theorem levi_of_radial {f : ℂ → ℝ} {a : ℝ} (h₀ : f 0 = 0)
    (hf : Tendsto (fun t ↦ f t / ‖t‖ ^ 2) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (leviQuotient f) (𝓝[≠] 0) (𝓝 a) := by
  have hm := hf.comp (rot_punctured (-1) (by norm_num))
  have hi := hf.comp (rot_punctured Complex.I Complex.I_ne_zero)
  have hn := hf.comp (rot_punctured (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
  have ht := ((hf.add hm).add (hi.add hn)).div_const 4
  rw [show (a + a + (a + a)) / 4 = a by ring] at ht
  apply ht.congr
  intro t
  simp only [leviQuotient, Function.comp_apply, neg_mul, one_mul, norm_neg, norm_mul,
    Complex.norm_I, h₀, mul_zero, sub_zero, add_div]

/-- A real part of a holomorphic germ contributes zero. The proof only uses
two divided differences and continuity of the second one at zero. -/
theorem leviQuotient_re {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (leviQuotient (fun t ↦ (f t).re)) (𝓝[≠] 0) (𝓝 0) := by
  let g := dslope (dslope f 0) 0
  let s := {z | AnalyticAt ℂ f z}
  have hs : s ∈ 𝓝 (0 : ℂ) := hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ f s := fun z hz ↦
    (show AnalyticAt ℂ f z from hz).differentiableAt.differentiableWithinAt
  have hg : ContinuousAt g 0 := by
    have hg' : DifferentiableOn ℂ g s := (Complex.differentiableOn_dslope hs).mpr
      ((Complex.differentiableOn_dslope hs).mpr hd)
    exact (hg'.differentiableAt hs).continuousAt
  have hex (z : ℂ) : f z = f 0 + z * dslope f 0 0 + z ^ 2 * g z := by
    have h₁ := sub_smul_dslope f 0 z
    have h₂ := sub_smul_dslope (dslope f 0) 0 z
    simp only [sub_zero, smul_eq_mul] at h₁ h₂
    unfold g
    linear_combination -h₁ - z * h₂
  let b := fun t : ℂ ↦ g t + g (-t) - (g (Complex.I * t) + g (-(Complex.I * t)))
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hi := ht.const_mul Complex.I
    rw [mul_zero] at hi
    have hm := ht.neg
    have hn := hi.neg
    rw [neg_zero] at hm hn
    simpa only [Function.comp_def, b, sub_self] using
      (((hg.tendsto.comp ht).add (hg.tendsto.comp hm)).sub
        ((hg.tendsto.comp hi).add (hg.tendsto.comp hn)))
  have hl : Tendsto (fun t : ℂ ↦ (t ^ 2 * b t) / ((‖t‖ ^ 2 : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hb ⊢
    refine hb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ht)
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      mul_div_cancel_left₀ _ hn]
  have hr := ((Complex.continuous_re.tendsto _).comp hl).div_const (4 : ℝ)
  rw [Complex.zero_re, zero_div] at hr
  apply hr.congr
  intro t
  have he : t ^ 2 * b t = f t + f (-t) + (f (Complex.I * t) + f (-(Complex.I * t))) -
      (f 0 + f 0 + (f 0 + f 0)) := by
    rw [hex t, hex (-t), hex (Complex.I * t), hex (-(Complex.I * t)), neg_sq, neg_sq,
      mul_pow, Complex.I_sq]
    unfold b
    ring
  simp only [Function.comp_apply, he, Complex.div_ofReal_re, Complex.sub_re, Complex.add_re,
    leviQuotient]
  ring

private theorem leviQuotient_change {f g : ℂ → ℝ} {l : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), f z - f 0 = g z - 2 * (l z).re) :
    (fun t ↦ leviQuotient g t - 2 * leviQuotient (fun s ↦ (l s).re) t) =ᶠ[𝓝[≠] 0]
      leviQuotient f := by
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  have h₀ : g 0 = 2 * (l 0).re := sub_eq_zero.mp (h.self_of_nhds.symm.trans (sub_self _))
  filter_upwards [ht.eventually h, hm.eventually h, hi.eventually h, hn.eventually h]
    with t h₁ h₂ h₃ h₄
  simp only [leviQuotient, sub_eq_iff_eq_add.mp h₁, sub_eq_iff_eq_add.mp h₂,
    sub_eq_iff_eq_add.mp h₃, sub_eq_iff_eq_add.mp h₄, h₀]
  ring

/-- The same real-valued function on the whole graph chart has a four-point
Levi limit at *each* horizontal point. In contrast to `graphPotential_limit`,
the centre `B` is not moved to the point at which we take the limit. -/
theorem graphPotential_levi_limit (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hb : F x ∈ B.hood) (u : E) :
    Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential B (F (x + t • u))))
      (𝓝[≠] 0) (𝓝 (-pair M (lowering F x u) (lowering F x u)).re) := by
  let d := fun t : ℂ ↦ x + t • u
  have hd : AnalyticAt ℂ d 0 := analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have hd₀ : d 0 = x := by simp [d]
  let q := F ∘ d
  have hq : Tendsto q (𝓝 0) (𝓝 (F x)) := by
    have ht := hd.continuousAt.tendsto
    rw [hd₀] at ht
    exact hf.continuousAt.tendsto.comp ht
  have hq₀ : q 0 = F x := congrArg F hd₀
  have hqB : ∀ᶠ t in 𝓝 (0 : ℂ), q t ∈ B.hood := by
    change ∀ᶠ t in 𝓝 (0 : ℂ), ∀ p ∈ M.steps, dist ((q t).P p) (B.P p) < 1
    apply (eventually_all_finset _).mpr
    intro p hp
    exact (((Flag.continuous_P p).continuousAt.tendsto.comp hq).dist
      tendsto_const_nhds).eventually (gt_mem_nhds (hb p hp))
  have hqC : ∀ᶠ t in 𝓝 (0 : ℂ), q t ∈ (F x).hood := hq.eventually (F x).hood_mem_nhds
  have h := sameStepRanks_of_overlap hb (F x).mem_hood
  let r := fun t ↦ pluckerChange h (q t) / pluckerChange h (F x)
  have hr : AnalyticAt ℂ r 0 := by
    have hA : AnalyticAt ℂ (fun y ↦ pluckerChange h (F y)) (d 0) := by
      rw [hd₀]
      exact analyticAt_pluckerChange h hf hb
    exact (hA.fun_comp hd).div_const
  have hr₀ : r 0 = 1 := by
    unfold r
    rw [hq₀, div_self (pluckerChange_ne h hb (F x).mem_hood)]
  have hl := leviQuotient_re (hr.clog (hr₀.symm ▸ Complex.one_mem_slitPlane))
  have hg := levi_of_radial (f := fun t ↦ graphPotential (F x) (q t))
    (by rw [hq₀, graphPotential_self]) (graphPotential_limit hf u)
  have ht := hg.sub (hl.const_mul 2)
  rw [mul_zero, sub_zero] at ht
  apply ht.congr'
  apply leviQuotient_change (f := fun t ↦ graphPotential B (q t))
  filter_upwards [hqB, hqC] with t htB htC
  rw [hq₀]
  exact graphPotential_change h hb htB htC

/-- Strict positivity in a fixed graph chart detects exactly the nonzero
period differential, with no assumption that the base point is unramified. -/
theorem graphPotential_levi_positive_iff (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hb : F x ∈ B.hood) (u : E) :
    (∃ a : ℝ, 0 < a ∧ Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential B (F (x + t • u))))
      (𝓝[≠] 0) (𝓝 a)) ↔ u ∉ invisible (fun y ↦ (F y).fil) x := by
  rw [← graphPotential_positive_iff hf u]
  have h₁ := graphPotential_limit hf u
  have h₂ := graphPotential_levi_limit hf hb u
  constructor
  · rintro ⟨a,ha,hl⟩
    exact ⟨_, (tendsto_nhds_unique hl h₂) ▸ ha, h₁⟩
  · rintro ⟨a,ha,hl⟩
    exact ⟨_, (tendsto_nhds_unique hl h₁) ▸ ha, h₂⟩

/-- Semipositivity is asserted even at a ramification point; precisely the
invisible directions have zero four-point limit. -/
theorem graphPotential_levi_nonneg (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hb : F x ∈ B.hood) (u : E) :
    ∃ a : ℝ, 0 ≤ a ∧ (a = 0 ↔ u ∈ invisible (fun y ↦ (F y).fil) x) ∧
      Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential B (F (x + t • u)))) (𝓝[≠] 0) (𝓝 a) := by
  by_cases hu : u ∈ invisible (fun y ↦ (F y).fil) x
  · refine ⟨0,le_rfl,iff_of_true rfl hu,?_⟩
    rw [← lowering_ker hf, LinearMap.mem_ker] at hu
    have ht := graphPotential_levi_limit hf hb u
    rw [hu, Q478.Twelve.CentralPolarization.pair, LinearMap.comp_zero, map_zero,
      neg_zero, Complex.zero_re] at ht
    exact ht
  · obtain ⟨a,ha,ht⟩ := (graphPotential_levi_positive_iff hf hb u).mpr hu
    exact ⟨a,ha.le,iff_of_false ha.ne' hu,ht⟩

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.sm FinitePatch.irr FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- A single graph centre and a single lift work throughout the chart. The
four-point limit is semipositive everywhere on the patch; arbitrarily close
to the given point it is positive in every nonzero direction, at the same
points where the fixed tuple of exchange ratios has full rank. -/
theorem exists_fixed_positive_plucker_frame (x : P.O.ratPt) :
    let b := finBasis ℂ V
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B (finrank ℂ V))
        (e : Analytic.Chart P.O.ratPt (Cn n)) (s : Fin n → Exchange a),
      let q := D.flag ∘ e.symm
      let φ := fun z ↦ graphPotential B (q z)
      ChartHorizontal D.W D.flag ∧ x ∈ e.source ∧ D.coordinate b x a ≠ 0 ∧
      (∀ z ∈ e.target, e.symm z ∈ D.W → ∀ u : Cn n, ∃ c : ℝ, 0 ≤ c ∧
        (c = 0 ↔ u ∈ invisible (fun w ↦ (q w).fil) z) ∧
        Tendsto (leviQuotient (fun t : ℂ ↦ φ (z + t • u))) (𝓝[≠] 0) (𝓝 c)) ∧
      ∃ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ D.W ∧ D.coordinate b (e.symm z) a ≠ 0 ∧
        let g := fun w i ↦ D.coordinate b (e.symm w) (s i).index / D.coordinate b (e.symm w) a
        AnalyticAt ℂ g z ∧ Function.Surjective (fderiv ℂ g z) ∧
        ∀ u : Cn n, u ≠ 0 → ∃ c : ℝ, 0 < c ∧
          Tendsto (leviQuotient (fun t : ℂ ↦ φ (z + t • u))) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨B,D,a,e,s,hh,hx,ha,hf⟩ := F.exists_fixed_immersive_exchange x (finBasis ℂ V)
  refine ⟨B,D,a,e,s,hh,hx,ha,fun z hz hw u ↦ ?_,hf.mono ?_⟩
  · exact graphPotential_levi_nonneg (hh e z hz hw) (D.hood _ hw) u
  rintro z ⟨hz,hw,hn,hi,hg⟩
  refine ⟨hz,hw,hn,hg.1,hg.2,fun u hu ↦ ?_⟩
  apply (graphPotential_levi_positive_iff (hh e z hz hw) (D.hood _ hw) u).mpr
  rw [hi, Submodule.mem_bot]
  exact hu

end SelectedFrame

namespace Higgs.Plucker

/-! ### Changes of marking between two local period representatives

The two moving flags can now be different. Neither the auxiliary norm nor the
chosen ambient basis is assumed invariant. In particular the two graph hood
conditions must be checked separately. -/

open scoped ComplexConjugate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B C Q R : Flag M} {e : V ≃ₗ[ℂ] V} {m : ℕ}

/-- If the centres *also* correspond, the change matrix is constant: the
central projection removes the entire graph displacement. -/
theorem markedChange_constant (h : SameStepRanks B C) (h₀ : Carries e B C)
    (iso : ∀ u v, M.h (e u) (e v) = M.h u v) (hb : Q ∈ B.hood) (p : ℤ) :
    markedChange e h Q p = markedChange e h B p := by
  ext i j
  apply congrArg ((finBasis ℂ (C.fil p)).coord (finCongr (h p) i))
  apply Subtype.ext
  change C.P p (e (graphFrame B Q p j)) = C.P p (e (graphFrame B B p j))
  rw [h₀.projection iso, h₀.projection iso, graphFrame, graphFrame,
    Flag.P_graph hb, Flag.P_graph B.mem_hood]

/-- No phase or positive scalar remains in the *recentered* Gram ratio. -/
theorem stepGramRatio_marked (h₀ : Carries e B C) (he : Carries e Q R)
    (iso : ∀ u v, M.h (e u) (e v) = M.h u v) (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (p : ℤ) :
    stepGramRatio B Q p = stepGramRatio C R p := by
  have h := he.centerRanks hb hc
  have hn := markedChange_det_ne h h₀ B.mem_hood C.mem_hood p
  rw [stepGramRatio, stepGramRatio, graphGram_det_marked h he iso hc,
    graphGram_det_marked h h₀ iso C.mem_hood, markedChange_constant h h₀ iso hb,
    mul_div_mul_right _ _ hn, mul_div_mul_left _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hn)]

theorem graphPotential_marked (h₀ : Carries e B C) (he : Carries e Q R)
    (iso : ∀ u v, M.h (e u) (e v) = M.h u v) (hb : Q ∈ B.hood) (hc : R ∈ C.hood) :
    graphPotential B Q = graphPotential C R := by
  have h : gramRatio B Q = gramRatio C R :=
    Finset.prod_congr rfl fun p _ ↦ stepGramRatio_marked h₀ he iso hb hc p
  rw [graphPotential, graphPotential, h]

open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential

/-- The trace giving the four-point Levi limit is invariant under a single
polarized change of representative on the germ. -/
theorem levi_trace_marked {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F H : E → Flag M} {x : E} (hf : Horizontal (fun w ↦ (F w).fil) x)
    (hh : Horizontal (fun w ↦ (H w).fil) x) (iso : ∀ u v, M.h (e u) (e v) = M.h u v)
    (he : ∀ᶠ w in 𝓝 x, Carries e (F w) (H w)) (u : E) :
    (-pair M (lowering F x u) (lowering F x u)).re =
      (-pair M (lowering H x u) (lowering H x u)).re := by
  have hd : Tendsto (fun t : ℂ ↦ x + t • u) (𝓝[≠] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using (ht.smul_const u).const_add x
  apply tendsto_nhds_unique _ (graphPotential_limit hh u)
  apply (graphPotential_limit hf u).congr'
  filter_upwards [hd.eventually he, (hf.continuousAt.tendsto.comp hd).eventually (F x).hood_mem_nhds,
    (hh.continuousAt.tendsto.comp hd).eventually (H x).hood_mem_nhds] with t ht hF hH
  rw [graphPotential_marked he.self_of_nhds ht iso hF hH]

section Overlap
variable {X : Type} [TopologicalSpace X] [Plots X] {G : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] {period : X → Quotient (MulAction.orbitRel G (Flag M))}
    {x y : X} {n : ℕ}

/-- A single group element compares the two lifts on a neighbourhood, even
at a point with a stabilizer. Baire finds an open piece; real analytic
continuation of the polarized projections brings it back to the point. -/
theorem PeriodData.exists_marking (D : PeriodData period x B) (T : PeriodData period y C)
    (r : G → V ≃ₗ[ℂ] V) (iso : ∀ g u v, M.h (r g u) (r g v) = M.h u v)
    (act : ∀ g (A : Flag M), Carries (r g) A (g • A))
    (hD : ChartHorizontal D.W D.flag) (hT : ChartHorizontal T.W T.flag)
    (c : Analytic.Chart X (Cn n)) {z : Cn n} (hz : z ∈ c.target)
    (hd : c.symm z ∈ D.W) (ht : c.symm z ∈ T.W) :
    ∃ g : G, ∀ᶠ a in 𝓝 (c.symm z), g • D.flag a = T.flag a := by
  have hn : c.target ∩ c.symm ⁻¹' (D.W ∩ T.W) ∈ 𝓝 z :=
    inter_mem (c.open_target.mem_nhds hz) ((c.symm_regAt hz).continuousAt.preimage_mem_nhds
      ((D.opened.inter T.opened).mem_nhds ⟨hd,ht⟩))
  obtain ⟨U,⟨ho,hu,conn⟩,sub⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hn
  let : BaireSpace U := ho.baireSpace
  let : Nonempty U := ⟨⟨z, hu⟩⟩
  let F := D.flag ∘ c.symm
  let H := T.flag ∘ c.symm
  let L (g : G) (w : Cn n) := g • F w
  have hs (g : G) : Continuous (U.domRestrict (L g)) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    intro w hw
    obtain ⟨hw',hd',_⟩ := sub hw
    exact ((holAt_flag_smul_of_isometry r iso act g _).comp
      ((D.hol _ hd').comp (c.symm_regAt hw'))).continuousAt.continuousWithinAt
  have ht' : Continuous (U.domRestrict H) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    intro w hw
    exact ((T.hol _ (sub hw).2.2).comp (c.symm_regAt (sub hw).1)).continuousAt.continuousWithinAt
  have horb (w : U) : ∃ g, L g w = H w := by
    have he := (T.represent _ (sub w.property).2.2).trans (D.represent _ (sub w.property).2.1).symm
    exact MulAction.orbitRel_apply.mp (Quotient.exact he)
  have ha (g : G) (i : ℤ) : AnalyticOnNhd ℝ (fun w ↦ (L g w).P i) U := by
    let A : Op V := (r g).toContinuousLinearEquiv.toContinuousLinearMap
    let A' : Op V := (r g).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he : (fun w ↦ (L g w).P i) = fun w ↦ A * (F w).P i * A' := by
      funext w
      ext v
      obtain ⟨a,rfl⟩ := (r g).surjective v
      change (g • F w).P i (r g a) = r g ((F w).P i ((r g).symm (r g a)))
      rw [LinearEquiv.symm_apply_apply, (act g (F w)).projection (iso g)]
    rw [he]
    intro w hw
    have hf := Horizontal.analyticAt_P (F := F) (hD c w (sub hw).1 (sub hw).2.1) i
    exact (analyticAt_const.mul hf).mul analyticAt_const
  have hh (i : ℤ) : AnalyticOnNhd ℝ (fun w ↦ (H w).P i) U :=
    fun w hw ↦ Horizontal.analyticAt_P (F := H) (hT c w (sub hw).1 (sub hw).2.2) i
  obtain ⟨g,hg⟩ := exists_global_change hs ht' horb (by
    rintro g W hw ⟨a,ha'⟩ he
    have hn' : L g =ᶠ[𝓝 a.val] H := by
      filter_upwards [ho.isOpenMap_subtype_val.image_mem_nhds (hw.mem_nhds ha')] with w h
      obtain ⟨b,hb,rfl⟩ := h
      exact he hb
    funext w
    apply Flag.P_injective
    funext i
    exact (ha g i).eqOn_of_preconnected_of_eventuallyEq (hh i) conn.isPreconnected a.property
      (hn'.fun_comp (fun A ↦ A.P i)) w.property)
  have hz' : Tendsto c (𝓝 (c.symm z)) (𝓝 z) := by
    simpa only [c.right_inv hz] using (c.regAt (c.map_target hz)).continuousAt.tendsto
  refine ⟨g,?_⟩
  filter_upwards [hz'.eventually (ho.eventually_mem hu),c.eventually_left_inv (c.map_target hz)]
    with a ha' he
  have hg' : g • D.flag (c.symm (c a)) = T.flag (c.symm (c a)) := congrFun hg ⟨_,ha'⟩
  rwa [he] at hg'

omit [Countable G] in
/-- The whole list of minors has a common holomorphic unit on a neighbourhood;
the two lists of normalized values are identical after transporting the ambient
basis. Neither the pivot nor an evaluation comparison is an input. -/
theorem PeriodData.transport_coordinates (D : PeriodData period x B) (T : PeriodData period y C)
    {a : X} (hd : a ∈ D.W) (ht : a ∈ T.W)
    (he : ∀ᶠ w in 𝓝 a, Carries e (D.flag w) (T.flag w)) (b : Basis (Fin m) ℂ V) :
    ∃ (h : SameStepRanks B C) (j : System.Index B m),
      let κ := markedJump e h ∘ D.flag
      let t := fun w k ↦ T.coordinate (b.map e) w (jumpIndexEquiv h m k)
      ∀ᶠ w in 𝓝 a, HolAt κ w ∧ κ w ≠ 0 ∧ D.coordinate b w j ≠ 0 ∧ t w j ≠ 0 ∧
        ∀ k, D.coordinate b w k = κ w * t w k ∧
          D.coordinate b w k / D.coordinate b w j = t w k / t w j := by
  have h := he.self_of_nhds.centerRanks (D.hood _ hd) (T.hood _ ht)
  obtain ⟨j,hj⟩ := D.exists_ne b hd
  refine ⟨h,j,?_⟩
  filter_upwards [he, D.opened.eventually_mem hd, T.opened.eventually_mem ht,
    (D.hol_coordinate b hd j).continuousAt.eventually_ne hj] with w hw hd' ht' hj'
  have hn := markedJump_ne h hw (D.hood _ hd') (T.hood _ ht')
  have hm (k) : D.coordinate b w k = markedJump e h (D.flag w) *
      T.coordinate (b.map e) w (jumpIndexEquiv h m k) := graphCoordinate_marked b h hw (T.hood _ ht') k
  refine ⟨(hol_markedJump e h (D.hood _ hd')).comp (D.hol _ hd'),hn,hj',?_,fun k ↦ ⟨hm k,?_⟩⟩
  · rw [hm] at hj'
    exact (mul_ne_zero_iff.mp hj').2
  · rw [hm k, hm j, mul_div_mul_left _ _ hn]

omit [Countable G] in
/-- The *fixed* potentials need not agree. Their four-point limits do agree,
including at ramification points and for every direction of the same base chart. -/
theorem PeriodData.common_levi (D : PeriodData period x B) (T : PeriodData period y C)
    (hD : ChartHorizontal D.W D.flag) (hT : ChartHorizontal T.W T.flag)
    (c : Analytic.Chart X (Cn n)) {z : Cn n} (hz : z ∈ c.target)
    (hd : c.symm z ∈ D.W) (ht : c.symm z ∈ T.W)
    (iso : ∀ u v, M.h (e u) (e v) = M.h u v)
    (he : ∀ᶠ w in 𝓝 (c.symm z), Carries e (D.flag w) (T.flag w)) (u : Cn n) :
    let F := D.flag ∘ c.symm
    let H := T.flag ∘ c.symm
    ∃ a : ℝ, 0 ≤ a ∧ (a = 0 ↔ u ∈ invisible (fun w ↦ (F w).fil) z) ∧
      (a = 0 ↔ u ∈ invisible (fun w ↦ (H w).fil) z) ∧
      Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential B (F (z + t • u)))) (𝓝[≠] 0) (𝓝 a) ∧
      Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential C (H (z + t • u)))) (𝓝[≠] 0) (𝓝 a) := by
  have hf := hD c z hz hd
  have hh := hT c z hz ht
  have h := levi_trace_marked (F := D.flag ∘ c.symm) (H := T.flag ∘ c.symm) hf hh iso
    ((c.symm_regAt hz).continuousAt.eventually he) u
  obtain ⟨a,ha,ka,la⟩ := graphPotential_levi_nonneg hf (D.hood _ hd) u
  obtain ⟨b,_,kb,lb⟩ := graphPotential_levi_nonneg hh (T.hood _ ht) u
  have hab : a = b := (tendsto_nhds_unique la (graphPotential_levi_limit hf (D.hood _ hd) u)).trans
    (h.trans (tendsto_nhds_unique (graphPotential_levi_limit hh (T.hood _ ht) u) lb))
  subst b
  exact ⟨a,ha,ka,kb,la,lb⟩

end Overlap

section RealMarking
open scoped TensorProduct
open Q478.Twelve.PolarizedFrames FlagIsometry
variable {X W : Type} [TopologicalSpace X] [Plots X] [AddCommGroup W] [Module ℝ W]
    (ι : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (s : ℂ)
    (form : ∀ u v, M.h (realIn ι u) (realIn ι v) = s * (q u v : ℂ))
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) [Countable Γ] (pres : Γ ≤ realIsometries q)

/-- For the actual complexified subgroup action no transition or invariance
hypothesis on the lifts is needed. This is a germ statement, not an assertion
that independently selected translates agree on triple intersections. -/
theorem PeriodData.subgroup_marking :
    letI := subgroupAction ι q s form Γ pres
    ∀ {period : X → Quotient (MulAction.orbitRel Γ (Flag M))} {x y : X}
      (D : PeriodData period x B) (T : PeriodData period y C),
      ChartHorizontal D.W D.flag → ChartHorizontal T.W T.flag →
      ∀ {n : ℕ} (c : Analytic.Chart X (Cn n)) {z : Cn n}, z ∈ c.target →
        c.symm z ∈ D.W → c.symm z ∈ T.W →
        ∃ g : Γ, (∀ u v, M.h (rho ι g u) (rho ι g v) = M.h u v) ∧
          ∀ᶠ w in 𝓝 (c.symm z), Carries (rho ι g) (D.flag w) (T.flag w) := by
  let := subgroupAction ι q s form Γ pres
  intro period x y D T hD hT n c z hz hd ht
  have iso := iso_of_polarization ι q s form (subgroup_preserves q Γ pres)
  have act := mem_realAction ι q s form (subgroup_preserves q Γ pres)
  obtain ⟨g,hg⟩ := D.exists_marking T (rho ι) iso act hD hT c hz hd ht
  refine ⟨g,iso g,?_⟩
  filter_upwards [hg] with w hw
  rw [← hw]
  exact act g _

end RealMarking

end Higgs.Plucker

namespace Higgs.Plucker

/-! ### Polarized differential in different local frames

A local change of marking can relate two *different* polarized vector
spaces. Differentiate transported sections instead of identifying the
ambient graph charts or assuming that their auxiliary norms coincide. -/

open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open ImmersedPolarized ImmersedMetric
variable {V W E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V} {N : Model W}
    {e : V ≃ₗ[ℂ] W} {Q : Flag M} {R : Flag N} {F : E → Flag M} {H : E → Flag N} {x : E}

theorem Carries.graded_projection (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (p : ℤ) (v : V) :
    R.Q p (e v) = e (Q.Q p v) := by
  change R.P p (e v) - R.P (p+1) (e v) = e (Q.P p v - Q.P (p+1) v)
  rw [map_sub, he.projection iso, he.projection iso]

/-- A single marking on a germ transports the whole Higgs operator, not
only its nullspace or its squared norm. -/
theorem lowering_marked (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hh : Horizontal (fun y ↦ (H y).fil) x) (iso : ∀ u v, N.h (e u) (e v) = M.h u v)
    (he : ∀ᶠ y in 𝓝 x, Carries e (F y) (H y)) (u : E) :
    lowering H x u = e.conj (lowering F x u) := by
  have piece (p : ℤ) (v : V) (hv : v ∈ (F x).grade p) :
      lowering H x u (e v) = e (lowering F x u v) := by
    obtain ⟨s,hs,hsx,_⟩ := hf.lift p v hv.1
    let a := e.toContinuousLinearEquiv.toContinuousLinearMap
    have ht : IsSection (fun y ↦ (H y).fil) x p (e ∘ s) := by
      refine ⟨(a.analyticAt _).comp hs.hol, ?_⟩
      filter_upwards [he,hs.mem] with y hy hm
      exact (hy p _).mpr hm
    have hd : fderiv ℂ (e ∘ s) x u = e (fderiv ℂ s x u) :=
      DFunLike.congr_fun (a.hasFDerivAt.comp x hs.hol.differentiableAt.hasFDerivAt).fderiv u
    have hq := he.self_of_nhds.graded_projection iso
    have hl := lowering_section hh ht u
    rw [Function.comp_apply, hq, hd, hq, ← lowering_section hf hs u, hsx,
      Q_on_grade _ _ hv, ite_eq_left rfl] at hl
    exact hl
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, ← (F x).sum_Q v,
    map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ piece p _ ((F x).Q_mem p v)

/-- The full complex-valued pairing is invariant, including at rank drops. -/
theorem form_marked (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hh : Horizontal (fun y ↦ (H y).fil) x) (iso : ∀ u v, N.h (e u) (e v) = M.h u v)
    (he : ∀ᶠ y in 𝓝 x, Carries e (F y) (H y)) :
    form M (lowering F x) = form N (lowering H x) := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change -pair M (lowering F x u) (lowering F x v) = -pair N (lowering H x u) (lowering H x v)
  rw [lowering_marked hf hh iso he, lowering_marked hf hh iso he, pair_conj e iso]

/-- Read the same comparison in the actual tangent space of a smooth plot.
Neither lifting the tangent vectors to individual flag coordinates nor
injectivity of either period differential is a hypothesis. -/
theorem intrinsic_marked {X : Type} [TopologicalSpace X] [Plots X] {y : X} {n : ℕ}
    {U : Set X} {f : X → Flag M} {g : X → Flag N} (hy : y ∈ U) (hs : HasDim y n)
    (hf : HolAt f y) (hg : HolAt g y) (hf' : ChartHorizontal U f) (hg' : ChartHorizontal U g)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (he : ∀ᶠ t in 𝓝 y, Carries e (f t) (g t)) :
    intrinsic f y = intrinsic g y := by
  obtain ⟨c,hc⟩ := hs
  have ht := c.map_source hc
  have hm : c.symm (c y) ∈ U := by rwa [c.left_inv hc]
  have h₁ := hf' c _ ht hm
  have h₂ := hg' c _ ht hm
  have h₃ : ∀ᶠ t in 𝓝 (c y), Carries e (f (c.symm t)) (g (c.symm t)) := by
    have he' : ∀ᶠ t in 𝓝 (c.symm (c y)), Carries e (f t) (g t) := by rwa [c.left_inv hc]
    exact (c.symm_regAt ht).continuousAt.eventually he'
  have h₄ := form_marked (F := f ∘ c.symm) (H := g ∘ c.symm) h₁ h₂ iso h₃
  have h₅ : HolAt f (c.symm (c y)) := by rwa [c.left_inv hc]
  have h₆ : HolAt g (c.symm (c y)) := by rwa [c.left_inv hc]
  rw [← c.left_inv hc]
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨u,rfl⟩ := (c.symm.holIsoAt ht).bijective_dHol.surjective u
  obtain ⟨v,rfl⟩ := (c.symm.holIsoAt ht).bijective_dHol.surjective v
  obtain ⟨u,rfl⟩ := (tgModel (c y)).symm.surjective u
  obtain ⟨v,rfl⟩ := (tgModel (c y)).symm.surjective v
  rw [intrinsic_chart ht h₅ h₁, intrinsic_chart ht h₆ h₂, h₄]

/-- The diagonal detects the radical at an arbitrary flag value, before
any immersion hypothesis or choice of a nonvanishing Plücker coordinate. -/
theorem intrinsic_semipositive {X : Type} [TopologicalSpace X] [Plots X]
    (q : X → Flag M) (z : X) :
    (intrinsic q z).IsSymm ∧ ∀ u : Tg z, 0 ≤ (intrinsic q z u u).re ∧
      ((intrinsic q z u u).re = 0 ↔ u ∈ LinearMap.ker (intrinsic q z)) := by
  let a := differential q z
  let N := M
  constructor
  · refine ⟨fun u v ↦ ?_⟩
    change starRingEnd ℂ (-pair N (a u) (a v)) = -pair N (a v) (a u)
    rw [map_neg, pair_symm (q z)]
  intro u
  rw [intrinsic_ker, LinearMap.mem_ker]
  change 0 ≤ (-pair N (a u) (a u)).re ∧ ((-pair N (a u) (a u)).re = 0 ↔ a u = 0)
  by_cases hu : a u = 0
  · simp [hu, Q478.Twelve.CentralPolarization.pair]
  have hd : OfDegree (q z) (-1) (a u) := graded_degree _ (dHol q z u)
  have hs : sg (-1) = -1 := by norm_num [sg]
  have hp : 0 < (-pair N (a u) (a u)).re := by simpa [hs] using pair_pos hd hu
  exact ⟨hp.le,iff_of_false hp.ne' hu⟩

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- For a polarized action the four-point value in a given base chart is
intrinsic to the selected period map. The witness used for uniqueness is
constructed from the finite patch; it is not a hypothesis on the family of
representatives. The zero directions are intrinsic as well. -/
theorem existsUnique_pluckerLevi (r : G → V ≃ₗ[ℂ] V)
    (iso : ∀ g u v, M.h (r g u) (r g v) = M.h u v)
    (act : ∀ g (A : Flag M), Carries (r g) A (g • A))
    {n : ℕ} (c : Analytic.Chart P.O.ratPt (Cn n)) {z : Cn n} (hz : z ∈ c.target) (u : Cn n) :
    ∃! a : ℝ, 0 ≤ a ∧ ∀ {y : P.O.ratPt} {C : Flag M} (T : PeriodData F.period y C),
      ChartHorizontal T.W T.flag → c.symm z ∈ T.W →
      let H := T.flag ∘ c.symm
      (a = 0 ↔ u ∈ invisible (fun w ↦ (H w).fil) z) ∧
        Tendsto (leviQuotient (fun t : ℂ ↦ graphPotential C (H (z + t • u)))) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨B,D,_,_,hD,_⟩ := F.exists_local_pivotFrame (c.symm z) (finBasis ℂ V)
  obtain ⟨a,ha,_,la⟩ := graphPotential_levi_nonneg (hD c z hz D.mem) (D.hood _ D.mem) u
  refine ⟨a,⟨ha,?_⟩,fun b hb ↦ tendsto_nhds_unique (hb.2 D hD D.mem).2 la⟩
  intro y C T hT ht
  obtain ⟨g,hg⟩ := D.exists_marking T r iso act hD hT c hz D.mem ht
  have he : ∀ᶠ w in 𝓝 (c.symm z), Carries (r g) (D.flag w) (T.flag w) := by
    filter_upwards [hg] with w hw
    rw [← hw]
    exact act g _
  obtain ⟨b,_,_,kb,lb,lt⟩ := D.common_levi T hD hT c hz D.mem ht (iso g) he u
  rw [tendsto_nhds_unique la lb]
  exact ⟨kb,lt⟩

/-! ### Determinant descent on the effective quotient sheets

This is a different construction from choosing a translate on an overlap
of two original lifts. The fibre is the centralizer in §4.1, Tate shifted;
its dimension, auxiliary normed space and model are allowed to depend on
the chart. We keep the original quotient transitions on those spaces. -/

open scoped TensorProduct
open Set
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 850000
attribute [local instance] FinitePatch.onto FinitePatch.sm FinitePatch.irr FinitePatch.ne

/-- A graph centre on an actual quotient sheet. No transition functions,
bases, metrics or regularity assertions are part of this data. -/
structure GriffithsPatch (F : SelectedFrame G H L f P) (K : P.Shrink) where
  D : F.Sheet K
  o : D.c.target

namespace GriffithsPatch
variable {F : SelectedFrame G H L f P} {K K' K'' : P.Shrink}
    (A : F.GriffithsPatch K) (B : F.GriffithsPatch K') (C : F.GriffithsPatch K'')
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {z : K.patch.O.ratPt} {w : K'.patch.O.ratPt} {u : K''.patch.O.ratPt}

/-- Use only the part of a sheet on which its fixed central basis works. -/
def domain : Set K.patch.O.ratPt :=
  interior (A.D.c.target ∩ A.D.flags h ⁻¹' (A.D.flags h A.o.val).hood)

theorem isOpen_domain : IsOpen (A.domain h) := isOpen_interior

theorem mem_domain : A.o.val ∈ A.domain h :=
  mem_interior_iff_mem_nhds.mpr (inter_mem (A.D.c.open_target.mem_nhds A.o.property)
    ((A.D.hol_flags h A.o.property).continuousAt.preimage_mem_nhds (Flag.hood_mem_nhds _)))

theorem in_sheet (hz : z ∈ A.domain h) : z ∈ A.D.c.target := (interior_subset hz).1

theorem in_graph (hz : z ∈ A.domain h) : A.D.flags h z ∈ (A.D.flags h A.o.val).hood :=
  (interior_subset hz).2

/-- The cover is exhaustive, not just a collection of possibly empty
analytic neighbourhoods. This uses the finite patch's actual surjection. -/
theorem cover (F : SelectedFrame G H L f P) (K : P.Shrink)
    (h : PureFrameGrading.Compatible b G F.A F.q) (z : K.patch.O.ratPt) :
    ∃ A : F.GriffithsPatch K, A.o.val = z ∧ z ∈ A.domain h := by
  obtain ⟨x,rfl⟩ := K.patch.g.ac_surjective z
  obtain ⟨D,hx,_⟩ := F.sheet_through K x
  have ht : K.patch.g.pt x ∈ D.c.target := by rw [← D.etale]; exact D.c.map_source hx
  let A : F.GriffithsPatch K := ⟨D,⟨_,ht⟩⟩
  exact ⟨A,rfl,A.mem_domain h⟩

/-- Exact comparison of the two normed centralizers at a common quotient
point. Only the base point is identified: the lifts need not coincide. -/
theorem carries (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) :
    Carries (A.D.transition b B.D (A.in_sheet h hz) (B.in_sheet h hw) e)
      (A.D.flags h z) (B.D.flags h w) :=
  (A.D.transition_preserves B.D h (A.in_sheet h hz) (B.in_sheet h hw) e).1

theorem ranks (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) :
    SameStepRanks (A.D.flags h A.o.val) (B.D.flags h B.o.val) :=
  (A.carries B h hz hw e).centerRanks (A.in_graph h hz) (B.in_graph h hw)

/-- Transition scalar of the product of the filtration determinants.
The domain is the overlap over the original quotient. -/
def factor (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) : ℂ :=
  markedDet (A.D.transition b B.D (A.in_sheet h hz) (B.in_sheet h hw) e)
    (A.ranks B h hz hw e) (A.D.flags h z)

theorem factor_ne (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) :
    A.factor B h hz hw e ≠ 0 :=
  markedDet_ne _ (A.carries B h hz hw e) (A.in_graph h hz) (B.in_graph h hw)

/-- A strict cocycle on three *independently* chosen quotient sheets, even
on different refinements. No det-one condition is imposed on stabilizers. -/
theorem factor_comp (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (hu : u ∈ C.domain h)
    (e : K.j.pt z = K'.j.pt w) (e' : K'.j.pt w = K''.j.pt u) :
    A.factor B h hz hw e * B.factor C h hw hu e' = A.factor C h hz hu (e.trans e') := by
  have hc := markedDet_comp (A.ranks B h hz hw e) (B.ranks C h hw hu e')
    (A.ranks C h hz hu (e.trans e')) rfl (A.carries B h hz hw e) (B.carries C h hw hu e')
    (A.in_graph h hz) (B.in_graph h hw) (C.in_graph h hu)
  rw [A.D.transition_comp b B.D C.D] at hc
  exact hc

theorem factor_self (hz : z ∈ A.domain h) : A.factor A h hz hz rfl = 1 := by
  have hc := A.factor_comp A A h hz hz hz rfl rfl
  exact mul_left_cancel₀ (A.factor_ne A h hz hz rfl) (hc.trans (mul_one _).symm)

theorem factor_reverse (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) :
    A.factor B h hz hw e * B.factor A h hw hz e.symm = 1 :=
  (A.factor_comp B A h hz hw hz e e.symm).trans (A.factor_self h hz)

/-- The local squared length of the product frame. -/
def metric (z : K.patch.O.ratPt) : ℝ := pluckerMetric (A.D.flags h A.o.val) (A.D.flags h z)

theorem metric_pos (hz : z ∈ A.domain h) : 0 < A.metric h z := pluckerMetric_pos (A.in_graph h hz)

theorem metric_glue (hz : z ∈ A.domain h) (hw : w ∈ B.domain h) (e : K.j.pt z = K'.j.pt w) :
    A.metric h z = ‖A.factor B h hz hw e‖ ^ 2 * B.metric h w :=
  pluckerMetric_marked _ rfl (A.carries B h hz hw e)
    (A.D.transition_preserves B.D h (A.in_sheet h hz) (B.in_sheet h hw) e).2.2 (B.in_graph h hw)

/-- Holomorphicity tested on an arbitrary family in the fibre product of
refinements. The second map only needs to be continuous: the chart-space
transition is locally constant and the remaining determinant uses the first. -/
theorem hol_factor_along {X : Type} [TopologicalSpace X] [Plots X]
    {a : X → K.patch.O.ratPt} {a' : X → K'.patch.O.ratPt} {U : Set X} {x : X}
    (ho : IsOpen U) (hx : x ∈ U) (ha : ContinuousOn a U) (ha' : ContinuousOn a' U)
    (ht : HolAt a x) (hd : ∀ y ∈ U, a y ∈ A.domain h) (he : ∀ y ∈ U, a' y ∈ B.domain h)
    (eq : ∀ y ∈ U, K.j.pt (a y) = K'.j.pt (a' y))
    {g : X → ℂ} (hg : ∀ y, ∀ hy : y ∈ U, g y = A.factor B h (hd y hy) (he y hy) (eq y hy)) :
    HolAt g x := by
  have hl := A.D.transition_locallyConstant b B.D
    (continuousOn_iff_continuous_domRestrict.mp ha) (continuousOn_iff_continuous_domRestrict.mp ha')
    (fun y ↦ A.in_sheet h (hd y.val y.property)) (fun y ↦ B.in_sheet h (he y.val y.property))
    (fun y ↦ eq y.val y.property)
  let e := A.D.transition b B.D (A.in_sheet h (hd x hx)) (B.in_sheet h (he x hx)) (eq x hx)
  have hc := ((hol_markedDet e (A.ranks B h (hd x hx) (he x hx) (eq x hx))
    (A.in_graph h (hd x hx))).comp (A.D.hol_flags h (A.in_sheet h (hd x hx)))).comp ht
  apply hc.congr
  rw [Filter.EventuallyEq, ← ho.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x,hx⟩ : U), eventually_map]
  filter_upwards [hl.eventually_eq ⟨x,hx⟩] with y hy
  rw [hg _ y.property, factor]
  exact congrArg (fun d ↦ markedDet d (A.ranks B h (hd x hx) (he x hx) (eq x hx))
    (A.D.flags h (a y.val))) hy.symm

/-! ### The Levi form of the actual local determinant metrics -/

open ImmersedPolarized ImmersedMetric

theorem horizontal_flags : ChartHorizontal A.D.c.target (A.D.flags h) := by
  intro n c y hy hm
  exact ((A.D.variation h c).lifts y ⟨hy,hm⟩).self_of_nhds.2.1

/-- Comparison along a smooth analytic test family of the fibre product.
The source and target may use unrelated refinements, sheets and centres.
The isometry of the two centralizers is obtained from the sheet transition. -/
theorem intrinsic_along {X : Type} [TopologicalSpace X] [Plots X]
    {a : X → K.patch.O.ratPt} {a' : X → K'.patch.O.ratPt} {U : Set X} {x : X} {n : ℕ}
    (ho : IsOpen U) (hx : x ∈ U) (hs : HasDim x n) (ha : HolOn a U) (ha' : HolOn a' U)
    (hd : ∀ y ∈ U, a y ∈ A.domain h) (he : ∀ y ∈ U, a' y ∈ B.domain h)
    (eq : ∀ y ∈ U, K.j.pt (a y) = K'.j.pt (a' y)) :
    intrinsic (A.D.flags h ∘ a) x = intrinsic (B.D.flags h ∘ a') x := by
  have hm (y) (hy : y ∈ U) := A.in_sheet h (hd y hy)
  have hm' (y) (hy : y ∈ U) := B.in_sheet h (he y hy)
  have hl := A.D.transition_locallyConstant b B.D
    (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp ha'.continuousOn)
    (fun y ↦ hm y.val y.property) (fun y ↦ hm' y.val y.property) (fun y ↦ eq y.val y.property)
  have hp := (A.D.transition_preserves B.D h (hm x hx) (hm' x hx) (eq x hx)).2.2
  refine intrinsic_marked hx hs ((A.D.hol_flags h (hm x hx)).comp (ha hx))
    ((B.D.hol_flags h (hm' x hx)).comp (ha' hx))
    (ChartHorizontal.comp (A.horizontal_flags h) A.D.c.open_target
      (fun _ hz ↦ A.D.hol_flags h hz) ha hm)
    (ChartHorizontal.comp (B.horizontal_flags h) B.D.c.open_target
      (fun _ hz ↦ B.D.hol_flags h hz) ha' hm') hp ?_
  rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x,hx⟩ : U), eventually_map]
  filter_upwards [hl.eventually_eq ⟨x,hx⟩] with y hy
  have hc := A.carries B h (hd y.val y.property) (he y.val y.property) (eq y.val y.property)
  exact hy ▸ hc

/-- The same statement evaluated on two, possibly different, tangent vectors. -/
theorem pullback_glue {X : Type} [TopologicalSpace X] [Plots X]
    {a : X → K.patch.O.ratPt} {a' : X → K'.patch.O.ratPt} {U : Set X} {x : X} {n : ℕ}
    (ho : IsOpen U) (hx : x ∈ U) (hs : HasDim x n) (ha : HolOn a U) (ha' : HolOn a' U)
    (hd : ∀ y ∈ U, a y ∈ A.domain h) (he : ∀ y ∈ U, a' y ∈ B.domain h)
    (eq : ∀ y ∈ U, K.j.pt (a y) = K'.j.pt (a' y)) (v w : Tg x) :
    intrinsic (A.D.flags h) (a x) (dHol a x v) (dHol a x w) =
      intrinsic (B.D.flags h) (a' x) (dHol a' x v) (dHol a' x w) := by
  have hc := A.intrinsic_along B h ho hx hs ha ha' hd he eq
  unfold intrinsic at hc
  rw [differential_comp (A.D.hol_flags h (A.in_sheet h (hd x hx))) (ha hx),
    differential_comp (B.D.hol_flags h (B.in_sheet h (he x hx))) (ha' hx)] at hc
  exact DFunLike.congr_fun (DFunLike.congr_fun hc v) w

theorem intrinsic_glue (A' : F.GriffithsPatch K) (hz : z ∈ A.domain h) (hz' : z ∈ A'.domain h) :
    intrinsic (A.D.flags h) z = intrinsic (A'.D.flags h) z := by
  exact A.intrinsic_along A' h (a := id) (a' := id)
    ((A.isOpen_domain h).inter (A'.isOpen_domain h)) ⟨hz,hz'⟩ (K.patch.O.π.hasDim_an z)
    (fun _ _ ↦ regAt_id) (fun _ _ ↦ regAt_id) (fun _ hy ↦ hy.1) (fun _ hy ↦ hy.2) (fun _ _ ↦ rfl)

open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential

/-- Pointwise Levi form on the smooth open patch. The chosen sheet is
immaterial by `levi_eq`. This does not choose an algebraic line or section. -/
def levi (F : SelectedFrame G H L f P) (K : P.Shrink)
    (h : PureFrameGrading.Compatible b G F.A F.q) (z : K.patch.O.ratPt) :
    Tg z →ₗ⋆[ℂ] Module.Dual ℂ (Tg z) :=
  intrinsic ((cover F K h z).choose.D.flags h) z

theorem levi_eq (hz : z ∈ A.domain h) : levi F K h z = intrinsic (A.D.flags h) z :=
  (cover F K h z).choose.intrinsic_glue h A (cover F K h z).choose_spec.2 hz

/-- The radical is the kernel of the original graded period differential,
including at critical points. -/
theorem levi_ker (hz : z ∈ A.domain h) :
    LinearMap.ker (levi F K h z) = LinearMap.ker (differential A.D.period z) := by
  rw [A.levi_eq h hz, intrinsic_ker, A.D.graded_kernel h (A.in_sheet h hz)]

/-- The form is Hermitian and semipositive also where the differential is
not injective. The real diagonal vanishes precisely on the radical. -/
theorem levi_semipositive (F : SelectedFrame G H L f P) (K : P.Shrink)
    (h : PureFrameGrading.Compatible b G F.A F.q) (z : K.patch.O.ratPt) :
    (levi F K h z).IsSymm ∧ ∀ u : Tg z, 0 ≤ (levi F K h z u u).re ∧
      ((levi F K h z u u).re = 0 ↔ u ∈ LinearMap.ker (levi F K h z)) := by
  obtain ⟨A,_,hz⟩ := cover F K h z
  rw [A.levi_eq h hz]
  exact intrinsic_semipositive _ _

/-- Regularity includes positivity of the Gram determinant in every basis.
No assumption of an immersive centre is needed for this open dense locus. -/
theorem levi_regular_open_dense (F : SelectedFrame G H L f P) (K : P.Shrink)
    (h : PureFrameGrading.Compatible b G F.A F.q) :
    IsOpen {z | Regular (levi F K h z)} ∧ Dense {z | Regular (levi F K h z)} := by
  have hloc (A : F.GriffithsPatch K) (z) (hz : z ∈ A.domain h) :
      Regular (levi F K h z) ↔ Function.Injective (differential (A.D.flags h) z) := by
    rw [A.levi_eq h hz, intrinsic_regular_iff]
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨A,_,ha⟩ := cover F K h z
    have hi := (hloc A z ha).mp hz
    filter_upwards [(A.isOpen_domain h).eventually_mem ha,
      (A.D.graded_open_dense h).1.eventually_mem ⟨A.in_sheet h ha,hi⟩] with y hy hy'
    exact (hloc A y hy).mpr hy'.2
  · intro z
    obtain ⟨A,_,ha⟩ := cover F K h z
    have he := (A.D.graded_open_dense h).2 (A.in_sheet h ha)
    exact closure_mono (fun y hy ↦ (hloc A y hy.1).mpr hy.2.2)
      ((A.isOpen_domain h).inter_closure ⟨ha,he⟩)

/-- The null directions can be tested with ordinary derivatives of just the
single-row exchange ratios of the *original* flag. No equality of the two
polarizations or of the two spaces of periods is imposed. -/
theorem levi_zero_iff_exchange {n m : ℕ} (c : Analytic.Chart K.patch.O.ratPt (Cn n))
    {y : Cn n} (hy : y ∈ c.target) (hz : c.symm y ∈ A.domain h)
    (β : Basis (Fin m) ℂ V) {C : Flag M} (hc : A.D.period (c.symm y) ∈ C.hood)
    {a : System.Index C m} (ha : graphCoordinate β C (A.D.period (c.symm y)) a ≠ 0) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    (levi F K h (c.symm y) d d).re = 0 ↔ ∀ s : Exchange a,
      fderiv ℂ (fun t ↦ graphCoordinate β C (A.D.period (c.symm t)) s.index /
        graphCoordinate β C (A.D.period (c.symm t)) a) y v = 0 := by
  have hm := A.in_sheet h hz
  have hp := A.D.horizontal c y hy hm
  dsimp only
  rw [((levi_semipositive F K h _).2 _).2, A.levi_ker h hz, LinearMap.mem_ker,
    differential_chart hy (A.D.hol hm) hp, ← LinearMap.mem_ker,
    lowering_ker (F := A.D.period ∘ c.symm) hp]
  exact invisible_iff_exchange (F := A.D.period ∘ c.symm)
    ((A.D.hol hm).comp (c.symm_regAt hy)) hc ha v

/-- Pullbacks of the sheet-independent forms agree under further refinement.
The comparison does not require a preselected cover of the test family. -/
theorem levi_pullback (F : SelectedFrame G H L f P) (K K' : P.Shrink)
    (h : PureFrameGrading.Compatible b G F.A F.q) {X : Type} [TopologicalSpace X] [Plots X]
    {a : X → K.patch.O.ratPt} {a' : X → K'.patch.O.ratPt} {x : X} {n : ℕ}
    (hs : HasDim x n) (ha : HolAt a x) (ha' : HolAt a' x)
    (eq : ∀ᶠ y in 𝓝 x, K.j.pt (a y) = K'.j.pt (a' y)) (v w : Tg x) :
    levi F K h (a x) (dHol a x v) (dHol a x w) =
      levi F K' h (a' x) (dHol a' x v) (dHol a' x w) := by
  obtain ⟨A,_,hz⟩ := cover F K h (a x)
  obtain ⟨B,_,hw⟩ := cover F K' h (a' x)
  have hd := ha.continuousAt.eventually ((A.isOpen_domain h).eventually_mem hz)
  have he := ha'.continuousAt.eventually ((B.isOpen_domain h).eventually_mem hw)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp
    (ha.eventually.and (ha'.eventually.and (hd.and (he.and eq))))
  rw [A.levi_eq h hz, B.levi_eq h hw]
  exact A.pullback_glue B h ho hx hs (fun _ hy ↦ (hu hy).1) (fun _ hy ↦ (hu hy).2.1)
    (fun _ hy ↦ (hu hy).2.2.1) (fun _ hy ↦ (hu hy).2.2.2.1) (fun _ hy ↦ (hu hy).2.2.2.2) v w

private theorem leviQuotient_of_add_const {f g : ℂ → ℝ} {r : ℝ}
    (hfg : ∀ᶠ t in 𝓝 (0 : ℂ), f t = g t + r) :
    leviQuotient f =ᶠ[𝓝[≠] 0] leviQuotient g := by
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  filter_upwards [ht.eventually hfg, hm.eventually hfg, hi.eventually hfg, hn.eventually hfg]
    with t h₁ h₂ h₃ h₄
  simp only [leviQuotient,h₁,h₂,h₃,h₄,hfg.self_of_nhds]
  ring

/-- The four-point second difference of the negative logarithm of the actual
squared length in a *fixed* graph frame. Its limit is the value of `levi`,
not just an unspecified nonnegative number. -/
theorem metric_levi_limit {n : ℕ} (c : Analytic.Chart K.patch.O.ratPt (Cn n))
    {y : Cn n} (hy : y ∈ c.target) (hz : c.symm y ∈ A.domain h) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    Tendsto (leviQuotient (fun t : ℂ ↦ -Real.log (A.metric h (c.symm (y + t • v)))))
      (𝓝[≠] 0) (𝓝 (levi F K h (c.symm y) d d).re) := by
  have hm := A.in_sheet h hz
  have hh := A.horizontal_flags h c y hy hm
  dsimp only
  rw [A.levi_eq h hz, intrinsic_chart hy (A.D.hol_flags h hm) hh]
  have hd : Tendsto (fun t : ℂ ↦ y + t • v) (𝓝 0) (𝓝 y) := by
    have ht : Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [zero_smul, add_zero] using (ht.smul_const v).const_add y
  have he := ((c.symm_regAt hy).continuousAt.tendsto.comp hd).eventually
    ((A.isOpen_domain h).eventually_mem hz)
  apply (graphPotential_levi_limit (F := A.D.flags h ∘ c.symm) hh (A.in_graph h hz) v).congr'
  apply leviQuotient_of_add_const (r := Real.log (A.metric h A.o.val))
  filter_upwards [he] with t ht
  exact graphPotential_eq_log_metric (A.in_graph h ht)

end GriffithsPatch

end SelectedFrame

/-! ### Split local evaluation and moving equations in the fixed ambient dual -/

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q R : Flag M} {m : ℕ}

/-- Restrict an ambient covector to the moving step, expressed on the *fixed*
central space. The same map reads every local Plücker column. -/
def graphRead (B Q : Flag M) (p : ℤ) : Dual ℂ V →ₗ[ℂ] Dual ℂ (B.fil p) :=
  ((B.graph Q p).toLinearMap.comp (B.fil p).subtype).dualMap

/-- A constant splitting, independent of the point of the graph chart. -/
def graphExtend (B : Flag M) (p : ℤ) : Dual ℂ (B.fil p) →ₗ[ℂ] Dual ℂ V :=
  ((B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)).dualMap

theorem graphRead_extend (h : Q ∈ B.hood) (p : ℤ) :
    Function.RightInverse (graphExtend B p) (graphRead B Q p) := by
  intro l
  ext v
  apply congrArg l
  exact (graphEquiv h p).symm_apply_apply v

theorem graphRead_ker (h : Q ∈ B.hood) (p : ℤ) :
    (graphRead B Q p).ker = (Q.fil p).dualAnnihilator := by
  ext l
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro he w hw
    have hz : l (((graphEquiv h p) ((graphEquiv h p).symm ⟨w,hw⟩)) : V) = 0 :=
      LinearMap.congr_fun he _
    rwa [LinearEquiv.apply_symm_apply] at hz
  · intro he
    exact LinearMap.ext fun v ↦ he _ (B.graph_mem Q p v)

/-- The moving relations of the readout, represented in the ambient dual. -/
def graphRel (B Q : Flag M) (p : ℤ) : Module.End ℂ (Dual ℂ V) :=
  LinearMap.id - (graphExtend B p).comp (graphRead B Q p)

theorem graphRel_mem (h : Q ∈ B.hood) (p : ℤ) (l : Dual ℂ V) :
    graphRel B Q p l ∈ (Q.fil p).dualAnnihilator := by
  rw [← graphRead_ker h, LinearMap.mem_ker]
  change graphRead B Q p (l - graphExtend B p (graphRead B Q p l)) = 0
  rw [map_sub, graphRead_extend h p _, sub_self]

theorem graphRel_fixed (h : Q ∈ B.hood) (p : ℤ) {l : Dual ℂ V}
    (hl : l ∈ (Q.fil p).dualAnnihilator) : graphRel B Q p l = l := by
  rw [← graphRead_ker h, LinearMap.mem_ker] at hl
  change l - graphExtend B p (graphRead B Q p l) = l
  rw [hl,map_zero,sub_zero]

theorem graphRel_absorb (h : Q ∈ B.hood) (R : Flag M) (p : ℤ) (l : Dual ℂ V) :
    graphRel B Q p (graphRel B R p l) = graphRel B Q p l := by
  have he (u : Dual ℂ (B.fil p)) : graphRel B Q p (graphExtend B p u) = 0 := by
    change graphExtend B p u - graphExtend B p (graphRead B Q p (graphExtend B p u)) = 0
    rw [graphRead_extend h p u, sub_self]
  change graphRel B Q p (l - graphExtend B p (graphRead B R p l)) = _
  rw [map_sub, he, sub_zero]

/-- Transport the kernel, not just its dimension. In particular one fixed
basis at the centre supplies a full basis of relations at every moving point. -/
def graphRelEquiv (h : Q ∈ B.hood) (p : ℤ) :
    (B.fil p).dualAnnihilator ≃ₗ[ℂ] (Q.fil p).dualAnnihilator where
  toFun l := ⟨graphRel B Q p l, graphRel_mem h p l⟩
  invFun l := ⟨graphRel B B p l, graphRel_mem B.mem_hood p l⟩
  left_inv l := Subtype.ext ((graphRel_absorb B.mem_hood Q p l).trans
    (graphRel_fixed B.mem_hood p l.property))
  right_inv l := Subtype.ext ((graphRel_absorb h B p l).trans (graphRel_fixed h p l.property))
  map_add' l k := Subtype.ext (map_add (graphRel B Q p) (l : Dual ℂ V) (k : Dual ℂ V))
  map_smul' c l := Subtype.ext (map_smul (graphRel B Q p) c (l : Dual ℂ V))

theorem hol_graphRead (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps)
    (l : Dual ℂ V) (v : B.fil p) : HolAt (fun R ↦ graphRead B R p l v) Q := by
  let pr : (M.steps → Op V) →L[ℂ] Op V := ContinuousLinearMap.proj ⟨p,hp⟩
  let ev := ContinuousLinearMap.apply ℂ V (v : V)
  let u : StrongDual ℂ (M.steps → Op V) := l.toContinuousLinearMap.comp (ev.comp pr)
  exact flag_probe_hol (B,u) h

theorem hol_graphRel (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps) (l : Dual ℂ V) (v : V) :
    HolAt (fun R ↦ graphRel B R p l v) Q :=
  RegAt.sub regAt_const (hol_graphRead h hp l ⟨B.P p v,B.P_mem p v⟩)

/-- A basis-sized test for `LiesIn`, including at base points. Only the
moving relations from the fixed central annihilator are tested; neither a
stalk basis, a generating hypothesis nor an evaluation equality is needed. -/
theorem Block.liesIn_iff_graphRel {Z : Scheme.{0}} {n : ℕ} (A : Block Z n m)
    (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ) (h : Q ∈ B.hood) (p : ℤ) :
    A.LiesIn b t (Q.fil p) ↔ ∀ i, A.specialize b t (graphRel B Q p
      (finBasis ℂ (B.fil p).dualAnnihilator i)) = 0 := by
  have hker : A.LiesIn b t (Q.fil p) ↔ (Q.fil p).dualAnnihilator ≤ (A.specialize b t).ker := by
    constructor
    · rintro ⟨e,he⟩
      rw [A.ker_specialize b t e]
      exact Submodule.dualAnnihilator_anti (Submodule.span_le.mpr (Set.range_subset_iff.mpr he))
    · intro hk
      obtain ⟨e⟩ := A.rank.exists_os_basis t.support
      rw [A.ker_specialize b t e] at hk
      have hs := Submodule.dualCoannihilator_anti hk
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq,
        Subspace.dualAnnihilator_dualCoannihilator_eq] at hs
      exact ⟨e,fun i ↦ hs (Submodule.subset_span (Set.mem_range_self i))⟩
  rw [hker]
  constructor
  · exact fun hk i ↦ LinearMap.mem_ker.mp (hk (graphRel_mem h p _))
  · intro he
    let d := (finBasis ℂ (B.fil p).dualAnnihilator).map (graphRelEquiv h p)
    have hz : (A.specialize b t).comp (Q.fil p).dualAnnihilator.subtype = 0 :=
      d.ext fun i ↦ he i
    exact fun l hl ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun hz ⟨l,hl⟩)

/-- A readout on the actual algebraic fibre, if it exists in this direction,
is forced by a constant extension of central covectors. This comparison is
valid even for rank-deficient specializations: no division by a minor. -/
theorem Block.liesIn_iff_factor_graphRead {Z : Scheme.{0}} {n : ℕ} (A : Block Z n m)
    (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ) (h : Q ∈ B.hood) (p : ℤ) :
    A.LiesIn b t (Q.fil p) ↔ ∃! d : Dual ℂ (B.fil p) →ₗ[ℂ] A.fiber t,
      ∀ k, d (graphRead B Q p (b.coord k)) = A.fiberCol t k := by
  rw [A.liesIn_iff_graphRel b t h p]
  let s := A.specialize b t
  have he (d : Dual ℂ (B.fil p) →ₗ[ℂ] A.fiber t)
      (hd : ∀ k, d (graphRead B Q p (b.coord k)) = A.fiberCol t k) :
      d.comp (graphRead B Q p) = s := by
    apply b.dualBasis.ext
    intro k
    rw [Basis.coe_dualBasis, LinearMap.comp_apply, hd]
    exact (A.specialize_coord b t k).symm
  constructor
  · intro hz
    let e := (finBasis ℂ (B.fil p).dualAnnihilator).map (graphRelEquiv h p)
    have hk : s.comp (Q.fil p).dualAnnihilator.subtype = 0 := e.ext fun i ↦ hz i
    refine ⟨s.comp (graphExtend B p),fun k ↦ ?_,fun d hd ↦ ?_⟩
    · have hl : s (b.coord k - graphExtend B p (graphRead B Q p (b.coord k))) = 0 :=
        LinearMap.congr_fun hk ⟨_,graphRel_mem h p (b.coord k)⟩
      rw [map_sub,sub_eq_zero] at hl
      exact hl.symm.trans (A.specialize_coord b t k)
    · ext v
      change d v = s (graphExtend B p v)
      rw [← he d hd, LinearMap.comp_apply, graphRead_extend h p v]
  · rintro ⟨d,hd,_⟩ i
    let l : Dual ℂ V := finBasis ℂ (B.fil p).dualAnnihilator i
    change s (graphRel B Q p l) = 0
    have hk := graphRel_mem h p l
    rw [← graphRead_ker h,LinearMap.mem_ker] at hk
    rw [← he d hd,LinearMap.comp_apply,hk,map_zero]

/-- Nonzero projective comparison expressed entirely by generation and a
finite list of equations, one per element of a *fixed* kernel basis per jump. -/
theorem System.eval_graph_iff_graphRel {Z : Scheme.{0}} (S : System Z B m)
    (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ) (h : Q ∈ B.hood) :
    (∃ d : ℂ, d ≠ 0 ∧ ∀ a, t.eval (S.sectionAt a) = d * graphCoordinate b B Q a) ↔
      ∀ p, (S.block p).Generates t.support ∧ ∀ i,
        (S.block p).specialize b t (graphRel B Q p.val
          (finBasis ℂ (B.fil p.val).dualAnnihilator i)) = 0 := by
  rw [S.eval_graph_iff b t h]
  exact forall_congr' fun p ↦ and_congr_right' ((S.block p).liesIn_iff_graphRel b t h p.val)

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- Simultaneous split presentations of all moving steps on the whole
chosen neighbourhood. There is no pivot denominator and no assumed evaluation
formula. The determinants of these very maps give the tested coordinates. -/
theorem exists_split_local_plucker {m : ℕ} (x : P.O.ratPt) (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (D : PeriodData F.period x B),
      ChartHorizontal D.W D.flag ∧ F.PeriodTest D.W (D.coordinate b) ∧
      ∀ y ∈ D.W,
        (∀ p : ↥M.steps,
          Function.RightInverse (graphExtend B p.val) (graphRead B (D.flag y) p.val) ∧
          (graphRead B (D.flag y) p.val).ker = ((D.flag y).fil p.val).dualAnnihilator ∧
          (∀ l v, HolAt (fun z ↦ graphRead B (D.flag z) p.val l v) y) ∧
          (∀ l v, HolAt (fun z ↦ graphRel B (D.flag z) p.val l v) y)) ∧
        ∀ a, D.coordinate b y a = ∏ p : ↥(jumps B), (Matrix.of fun i k ↦
          graphRead B (D.flag y) p.val (b.coord (a p k)) (finBasis ℂ (B.fil p.val) i)).det := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem (F.B.obj u))
  refine ⟨_,D,hh,F.periodTest_graph D b,fun y hy ↦ ⟨fun p ↦ ?_,fun _ ↦ rfl⟩⟩
  have h := D.hood y hy
  exact ⟨graphRead_extend h _, graphRead_ker h _,
    fun l v ↦ (hol_graphRead h p.property l v).comp (D.hol y hy),
    fun l v ↦ (hol_graphRel h p.property l v).comp (D.hol y hy)⟩

end SelectedFrame

/-! ### Harmonic comparison for the determinant weight along a holomorphic disc -/

namespace Higgs.Plucker
open Metric InnerProductSpace

/-- The four-point Levi test on a complex line at a specified point. -/
def DiscLevi (f : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ Tendsto (leviQuotient (fun t ↦ f (z + t))) (𝓝[≠] 0) (𝓝 a)

section Comparison
variable {f g : ℂ → ℝ} {z : ℂ} {a : ℝ}

private theorem rotated_near {p : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, p w) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, p (z + t) ∧ p (z + -t) ∧ p (z + Complex.I * t) ∧
      p (z + -(Complex.I * t)) := by
  have he : ∀ᶠ t : ℂ in 𝓝 0, p (z + t) := by
    have ht : Tendsto (fun t : ℂ ↦ z + t) (𝓝 0) (𝓝 (z + 0)) := tendsto_id.const_add z
    rw [add_zero] at ht
    exact ht.eventually h
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  exact (ht.eventually he).and ((hm.eventually he).and ((hi.eventually he).and (hn.eventually he)))

private theorem levi_congr_near (h : f =ᶠ[𝓝 z] g) :
    leviQuotient (fun t ↦ f (z + t)) =ᶠ[𝓝[≠] 0] leviQuotient (fun t ↦ g (z + t)) := by
  filter_upwards [rotated_near h] with t ht
  simp only [leviQuotient,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,add_zero,h.self_of_nhds]

private theorem levi_le_zero_of_localMax (hm : IsLocalMax f z)
    (hl : Tendsto (leviQuotient (fun t ↦ f (z + t))) (𝓝[≠] 0) (𝓝 a)) : a ≤ 0 := by
  apply le_of_tendsto hl
  have he : ∀ᶠ w in 𝓝 z, f w ≤ f z := hm
  filter_upwards [rotated_near he] with t ht
  simp only [leviQuotient,add_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  linarith only [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2]

private theorem levi_norm_sq (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    leviQuotient (fun u ↦ ‖z + u‖ ^ 2) t = 1 := by
  rw [leviQuotient,add_zero,← sub_eq_add_neg,← sub_eq_add_neg,
    parallelogram_law_with_norm ℝ,parallelogram_law_with_norm ℝ,
    norm_mul,Complex.norm_I,one_mul]
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  field_simp
  ring

private theorem DiscLevi.strictify (hf : DiscLevi f z) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsLocalMax (fun y ↦ f y + ε * ‖y‖ ^ 2) z := by
  obtain ⟨a,ha,hl⟩ := hf
  intro hm
  apply (add_pos_of_nonneg_of_pos ha hε).not_ge
  apply levi_le_zero_of_localMax hm
  apply (hl.add_const ε).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := levi_norm_sq z (show t ≠ 0 from ht)
  unfold leviQuotient at he ⊢
  linear_combination -ε * he

/-- Maximum principle on a compact set. Only points above the proposed
bound have to be interior and pass the Levi test; no smooth boundary needed. -/
theorem discLevi_maximum {s : Set ℂ} {b : ℝ} (hs : IsCompact s) (hc : ContinuousOn f s)
    (hi : ∀ w ∈ s, b < f w → s ∈ 𝓝 w ∧ DiscLevi f w) (hz : z ∈ s) : f z ≤ b := by
  have hn : Continuous (fun w : ℂ ↦ ‖w‖ ^ 2) := continuous_norm.pow 2
  obtain ⟨v,_,hv⟩ := hs.exists_isMaxOn ⟨z,hz⟩ hn.continuousOn
  have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (ht.mul_const (‖v‖ ^ 2)).const_add b
  rw [zero_mul,add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨w,hw,hm⟩ := hs.exists_isMaxOn ⟨z,hz⟩
    (hc.add (continuous_const.mul hn : Continuous (fun w : ℂ ↦ ε * ‖w‖ ^ 2)).continuousOn)
  have hle : f w ≤ b := by
    by_contra! h
    obtain ⟨ho,hl⟩ := hi w hw h
    exact hl.strictify hε (hm.isLocalMax ho)
  exact (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg ‖z‖))).trans
    ((isMaxOn_iff.mp hm z hz).trans (add_le_add hle
      (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hv w hw) hε.le)))

/-- Subtracting an actual harmonic function preserves the test. Only a local
harmonic conjugate is used, so no simple connectedness is required. -/
theorem DiscLevi.sub_harmonic (hf : DiscLevi f z) (hg : HarmonicAt g z) :
    DiscLevi (fun w ↦ f w - g w) z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg.eventually
  have ho : HarmonicOnNhd g (ball z r) := fun _ hx ↦ hs hx
  obtain ⟨u,hu,he⟩ := ho.exists_analyticOnNhd_ball_re_eq
  have h₀ : AnalyticAt ℂ (fun t ↦ u (z + t)) 0 := by
    have ha : AnalyticAt ℂ u (z + 0) := by rw [add_zero]; exact hu _ (mem_ball_self hr)
    exact ha.comp (analyticAt_const.fun_add analyticAt_id)
  have hlim : Tendsto (leviQuotient (fun t ↦ g (z + t))) (𝓝[≠] 0) (𝓝 0) := by
    apply (leviQuotient_re h₀).congr'
    apply levi_congr_near (f := fun w ↦ (u w).re)
    filter_upwards [ball_mem_nhds z hr] with w hw using he hw
  obtain ⟨a,ha,hl⟩ := hf
  refine ⟨a,ha,?_⟩
  have h := hl.sub hlim
  rw [sub_zero] at h
  apply h.congr
  intro t
  unfold leviQuotient
  ring

/-- Comparison on a closed disc with *continuous boundary values*; the
comparison function need only be harmonic in the open disc. -/
theorem discLevi_compare {c : ℂ} {r : ℝ} (hc : ContinuousOn f (closedBall c r))
    (hi : ∀ w ∈ ball c r, DiscLevi f w) (hg : ContinuousOn g (closedBall c r))
    (hh : HarmonicOnNhd g (ball c r)) (he : ∀ w ∈ sphere c r, f w ≤ g w)
    (hz : z ∈ closedBall c r) : f z ≤ g z := by
  apply sub_nonpos.mp
  refine discLevi_maximum (isCompact_closedBall c r) (hc.sub hg) ?_ hz
  intro w hw h
  have hu : w ∈ ball c r := by
    by_contra h'
    have hs : w ∈ sphere c r := by rw [← closedBall_sdiff_ball]; exact ⟨hw,h'⟩
    exact h.not_ge (sub_nonpos.mpr (he w hs))
  exact ⟨mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall,
    (hi w hu).sub_harmonic (hh w hu)⟩

/-- A logarithmic barrier at an omitted centre. The function need not have
any value prescribed there. The outer circle is the only boundary tested. -/
theorem discLevi_punctured_compare {r : ℝ} (hr : 0 < r)
    (hc : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → ContinuousAt f w)
    (hi : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → DiscLevi f w)
    (hb : ∀ ε : ℝ, 0 < ε → Tendsto (fun w ↦ f w + ε * Real.log ‖w‖) (𝓝[≠] 0) atBot)
    (hg : ContinuousOn g (closedBall (0 : ℂ) r)) (hh : HarmonicOnNhd g (ball (0 : ℂ) r))
    (he : ∀ w ∈ sphere (0 : ℂ) r, f w ≤ g w)
    (hz : z ∈ closedBall (0 : ℂ) r) (hz' : z ≠ 0) : f z ≤ g z := by
  have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht' := (ht.mul_const (Real.log r - Real.log ‖z‖)).const_add (g z)
  rw [zero_mul,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let q := fun w ↦ f w - g w - (-ε) * Real.log ‖w‖
  have hg₀ : ContinuousAt g 0 := (hh _ (mem_ball_self hr)).1.continuousAt
  have hq : Tendsto q (𝓝[≠] 0) atBot := by
    apply ((hb ε hε).atBot_add (hg₀.neg.tendsto.mono_left nhdsWithin_le_nhds)).congr
    intro w
    dsimp [q]
    ring
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hq.eventually_lt_atBot (ε * Real.log r))
  let ρ := min ‖z‖ (δ / 2)
  have hρ : 0 < ρ := lt_min (norm_pos_iff.mpr hz') (half_pos hδ)
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let s := closedBall (0 : ℂ) r ∩ {w | ρ ≤ ‖w‖}
  have hne (w : ℂ) (hw : w ∈ s) : w ≠ 0 := norm_pos_iff.mp (hρ.trans_le hw.2)
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hqc : ContinuousOn q s := by
    intro w hw
    have hn : ContinuousAt (fun x : ℂ ↦ Real.log ‖x‖) w :=
      continuousAt_id.norm.log (norm_ne_zero_iff.mpr (hne w hw))
    exact (((hc w hw.1 (hne w hw)).continuousWithinAt.sub
      ((hg w hw.1).mono Set.inter_subset_left)).sub
        (continuousAt_const.mul hn).continuousWithinAt)
  have hmax : q z ≤ ε * Real.log r := by
    refine discLevi_maximum hs hqc ?_ ⟨hz,min_le_left ‖z‖ (δ/2)⟩
    intro w hw hwq
    have hn := hne w hw
    have hwr : w ∈ ball (0 : ℂ) r := by
      by_contra h
      have hws : w ∈ sphere (0 : ℂ) r := by rw [← closedBall_sdiff_ball]; exact ⟨hw.1,h⟩
      have e : ‖w‖ = r := by simpa only [mem_sphere,dist_zero_right] using hws
      dsimp [q] at hwq
      rw [e] at hwq
      linarith only [he w hws,hwq]
    have hwρ : ρ < ‖w‖ := by
      by_contra! h
      have hd : w ∈ ball (0 : ℂ) δ := by rw [mem_ball,dist_zero_right]; exact h.trans_lt hρδ
      exact hwq.not_ge (le_of_lt (hsmall ⟨hd,hn⟩))
    refine ⟨inter_mem (mem_of_superset (isOpen_ball.mem_nhds hwr) ball_subset_closedBall)
      (continuousAt_id.norm.eventually (le_mem_nhds hwρ)),?_⟩
    have hl : HarmonicAt (fun w : ℂ ↦ Real.log ‖w‖) w := analyticAt_id.harmonicAt_log_norm hn
    exact ((hi w hwr hn).sub_harmonic (hh w hwr)).sub_harmonic (hl.const_smul (c := -ε))
  dsimp [q] at hmax
  linarith only [hmax]

/-- The zero-weight bound on the reciprocal of the squared length suffices
for every positive logarithmic barrier. It is not deduced from horizontality. -/
theorem log_barrier_of_slow_inv {d : ℂ → ℝ} (hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), 0 < d w)
    (hs : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), (d w)⁻¹ ≤ C * ‖w‖ ^ (-η))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun w ↦ -Real.log (d w) + ε * Real.log ‖w‖) (𝓝[≠] 0) atBot := by
  obtain ⟨C,hC,h⟩ := hs (ε/2) (half_pos hε)
  have hl : Tendsto (fun w : ℂ ↦ Real.log ‖w‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine tendsto_atBot_mono' _ ?_ ((tendsto_const_nhds (x := Real.log C)).add_atBot
    (hl.const_mul_atBot (half_pos hε)))
  filter_upwards [hd,h,self_mem_nhdsWithin] with w hw hw' hn
  have hn' : 0 < ‖w‖ := norm_pos_iff.mpr hn
  have he := Real.log_le_log (inv_pos.mpr hw) hw'
  rw [Real.log_inv,Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn' _).ne',Real.log_rpow hn'] at he
  linarith only [he]

end Comparison

section DiscMetric
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {F : ℂ → Flag M} {z : ℂ}

/-- In graph gauge, restriction of the moving orthogonal projection to the
central step (followed by central projection) recovers the *inverse* Gram
matrix, up to the central Gram factor. No definite ambient form is needed. -/
theorem graphGram_mul_compression {Q : Flag M} (h : Q ∈ B.hood) (p : ℤ) :
    graphGram B Q p * stepMatrix B p (Q.P p) = graphGram B B p := by
  let b := finBasis ℂ (B.fil p)
  ext i j
  let w : B.fil p := ⟨B.P p (Q.P p (b j)), B.P_mem _ _⟩
  have hw : B.graph Q p w = Q.P p (b j) := by
    apply Flag.injOn_P (Flag.hood_close h p) (B.graph_mem _ _ _) (Q.P_mem _ _)
    exact (Flag.P_graph h p _).trans (B.P_P _ _)
  have hc (k : Fin (stepRank B p)) : stepMatrix B p (Q.P p) k j = b.repr w k :=
    LinearMap.toMatrix_apply b b
      (((B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)).comp
        ((Q.P p).toLinearMap.comp (B.fil p).subtype)) k j
  have he (k : Fin (stepRank B p)) : graphFrame B B p k = b k := by
    rw [graphFrame, Flag.graph_self]; exact B.P_eq (b k).property
  let l := ((M.h (B.graph Q p (b i))).comp (B.graph Q p).toLinearMap).comp (B.fil p).subtype
  have hs := congrArg l (b.sum_repr w)
  simp only [map_sum, map_smul, smul_eq_mul] at hs
  rw [Matrix.mul_apply]
  simp only [hc, graphGram, Matrix.of_apply, he]
  change (∑ k, l (b k) * b.repr w k) = M.h (b i) (b j)
  refine (Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)).trans (hs.trans ?_)
  change M.h (B.graph Q p (b i)) (B.graph Q p w) = _
  rw [hw, Q.h_P _ (B.graph_mem _ _ _), ← B.P_eq (b j).property, ← B.P_symm,
    Flag.P_graph h, B.P_eq (b i).property, B.P_eq (b j).property]

/-- A polynomial in projections, defined even when the graph formula no
longer has an inverse. The polynomial does not require any input flag. -/
def compressionDet (B : Flag M) (R : ℤ → Op V) : ℂ :=
  ∏ p ∈ M.steps, (stepMatrix B p (R p)).det

theorem continuous_compressionDet (B : Flag M) : Continuous (compressionDet B) := by
  unfold compressionDet
  apply continuous_finsetProd
  exact fun p _ ↦ ((stepMatrix B p).continuous_of_finiteDimensional.comp
    (continuous_apply p)).matrix_det

theorem inv_pluckerMetric_eq_compression {Q : Flag M} (h : Q ∈ B.hood) :
    (pluckerMetric B Q)⁻¹ = ‖compressionDet B Q.P‖ / pluckerMetric B B := by
  have he : pluckerMetric B Q * ‖compressionDet B Q.P‖ = pluckerMetric B B := by
    unfold pluckerMetric compressionDet
    rw [← norm_mul, ← Finset.prod_mul_distrib]
    exact congrArg norm (Finset.prod_congr rfl fun p _ ↦ by
      rw [← Matrix.det_mul, graphGram_mul_compression h])
  rw [← he]
  have hp := (pluckerMetric_pos h).ne'
  have hn : pluckerMetric B Q * ‖compressionDet B Q.P‖ ≠ 0 := by
    rw [he]; exact (pluckerMetric_pos B.mem_hood).ne'
  rw [eq_div_iff hn, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-- The reciprocal is uniformly bounded on the *whole* open graph hood.
Only the projections are put in closed balls, never the moving graph bases.
In particular this argument does not assume a compact subset of the hood. -/
theorem inv_pluckerMetric_bounded (B : Flag M) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q ∈ B.hood, (pluckerMetric B Q)⁻¹ ≤ C := by
  let : ProperSpace (Op V) := FiniteDimensional.proper ℂ _
  have hs : IsCompact {R : ℤ → Op V | ∀ p, R p ∈ closedBall (B.P p) 1} :=
    isCompact_pi_infinite fun p ↦ isCompact_closedBall (B.P p) 1
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (continuous_compressionDet B).continuousOn
  have hp := pluckerMetric_pos B.mem_hood
  refine ⟨max C 1 / pluckerMetric B B, div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hp, ?_⟩
  intro Q h
  rw [inv_pluckerMetric_eq_compression h]
  exact div_le_div_of_nonneg_right ((hC Q.P (fun p ↦ mem_closedBall.mpr
    (Flag.hood_close h p).le)).trans (le_max_left _ _)) hp.le

/-- The zero-weight growth bound follows from eventual membership in a
single graph hood, without any regularity assumption on the punctured map. -/
theorem slow_inv_pluckerMetric (hb : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w ∈ B.hood)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), (pluckerMetric B (F w))⁻¹ ≤ C * ‖w‖ ^ (-η) := by
  obtain ⟨C,hC,hm⟩ := inv_pluckerMetric_bounded B
  refine ⟨C,hC,?_⟩
  filter_upwards [hb, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with w hw hn hs
  rw [mem_closedBall, dist_zero_right] at hs
  exact (hm _ hw).trans (le_mul_of_one_le_right hC.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hn) hs (neg_nonpos.mpr hη.le)))

/-- Continuity follows by taking a determinant of Hermitian pairings of the
holomorphic graph columns. There is no assumed regularity of the metric. -/
theorem continuousAt_pluckerMetric (hf : Horizontal (fun y ↦ (F y).fil) z) (hb : F z ∈ B.hood) :
    ContinuousAt (fun w ↦ pluckerMetric B (F w)) z := by
  unfold pluckerMetric
  apply ContinuousAt.norm
  apply tendsto_finsetProd M.steps
  intro p _
  let u (i : Fin (stepRank B p)) (T : Op V) := T (finBasis ℂ (B.fil p) i : V)
  have hu (i) : Continuous (u i) := continuous_id.clm_apply continuous_const
  have hm : Continuous (fun T : Op V ↦ Matrix.of fun i j ↦ M.h (u i T) (u j T)) :=
    continuous_matrix fun i j ↦ M.continuous_h (hu i) (hu j)
  exact (hm.matrix_det.tendsto _).comp (hf.analyticAt_graph hb p).continuousAt.tendsto

/-- The fixed logarithmic determinant weight passes the four-point test
along an arbitrary horizontal disc, including at critical points. -/
theorem discLevi_pluckerMetric (hf : Horizontal (fun y ↦ (F y).fil) z) (hb : F z ∈ B.hood) :
    DiscLevi (fun w ↦ -Real.log (pluckerMetric B (F w))) z := by
  obtain ⟨a,ha,_,hl⟩ := graphPotential_levi_nonneg hf hb 1
  simp only [smul_eq_mul,mul_one] at hl
  refine ⟨a,ha,hl.congr' ?_⟩
  have he : ∀ᶠ w in 𝓝 z, F w ∈ B.hood := by
    change ∀ᶠ w in 𝓝 z, ∀ p ∈ M.steps, dist ((F w).P p) (B.P p) < 1
    apply (eventually_all_finset _).mpr
    intro p hp
    exact (((Flag.continuous_P p).continuousAt.tendsto.comp hf.continuousAt.tendsto).dist
      tendsto_const_nhds).eventually (gt_mem_nhds (hb p hp))
  filter_upwards [rotated_near he] with t ht
  simp only [leviQuotient,add_zero,graphPotential_eq_log_metric ht.1,
    graphPotential_eq_log_metric ht.2.1,graphPotential_eq_log_metric ht.2.2.1,
    graphPotential_eq_log_metric ht.2.2.2,graphPotential_eq_log_metric hb]
  ring

/-- Subharmonic comparison for a fixed graph basis, not for a separately
chosen basis at each point of the disc. -/
theorem pluckerMetric_disc_compare {c : ℂ} {r : ℝ} {g : ℂ → ℝ}
    (hf : ∀ w ∈ closedBall c r, Horizontal (fun y ↦ (F y).fil) w)
    (hb : ∀ w ∈ closedBall c r, F w ∈ B.hood) (hg : ContinuousOn g (closedBall c r))
    (hh : HarmonicOnNhd g (ball c r))
    (he : ∀ w ∈ sphere c r, -Real.log (pluckerMetric B (F w)) ≤ g w)
    (hz : z ∈ closedBall c r) : -Real.log (pluckerMetric B (F z)) ≤ g z := by
  refine discLevi_compare (f := fun w ↦ -Real.log (pluckerMetric B (F w))) ?_ ?_ hg hh he hz
  · exact fun w hw ↦ (((continuousAt_pluckerMetric (hf w hw) (hb w hw)).log
      (pluckerMetric_pos (hb w hw)).ne').neg).continuousWithinAt
  · exact fun w hw ↦ discLevi_pluckerMetric (hf w (ball_subset_closedBall hw))
      (hb w (ball_subset_closedBall hw))

/-- A single graph hood suffices on a punctured horizontal disc. The
compression determinant supplies the growth estimate; no extension of the
flag, the metric or the disc at zero is presumed. -/
theorem pluckerMetric_punctured_compare {r : ℝ} {g : ℂ → ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → Horizontal (fun y ↦ (F y).fil) w)
    (hb : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → F w ∈ B.hood)
    (hg : ContinuousOn g (closedBall (0 : ℂ) r)) (hh : HarmonicOnNhd g (ball (0 : ℂ) r))
    (he : ∀ w ∈ sphere (0 : ℂ) r, -Real.log (pluckerMetric B (F w)) ≤ g w)
    (hz : z ∈ closedBall (0 : ℂ) r) (hn : z ≠ 0) : -Real.log (pluckerMetric B (F z)) ≤ g z := by
  have hb' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w ∈ B.hood := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr)] with w hn hw
    exact hb w hw hn
  have hs := slow_inv_pluckerMetric hb'
  refine discLevi_punctured_compare (f := fun w ↦ -Real.log (pluckerMetric B (F w))) hr
    ?_ ?_ (log_barrier_of_slow_inv ?_ hs) hg hh he hz hn
  · exact fun w hw hw' ↦ ((continuousAt_pluckerMetric (hf w hw hw') (hb w hw hw')).log
      (pluckerMetric_pos (hb w hw hw')).ne').neg
  · exact fun w hw hw' ↦ discLevi_pluckerMetric (hf w (ball_subset_closedBall hw) hw')
      (hb w (ball_subset_closedBall hw) hw')
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
      with w hw hw'
    exact pluckerMetric_pos (hb w hw' hw)

omit [FiniteDimensional ℂ V] in
/-- Pull a chart-horizontal flag back by a holomorphic parameter of arbitrary dimension. -/
theorem horizontal_of_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Plots E] [IsHolModel E]
    {z : E} {X : Type} [TopologicalSpace X] [Plots X]
    {U : Set X} {q : X → Flag M} {φ : E → X} {n : ℕ} (hq : ChartHorizontal U q)
    (hp : HolAt φ z) (hU : φ z ∈ U) (hd : HasDim (φ z) n) :
    Horizontal (fun y ↦ (q (φ y)).fil) z := by
  obtain ⟨c,hc⟩ := hd
  have hs := c.map_source hc
  have hm : c.symm (c (φ z)) ∈ U := by rwa [c.left_inv hc]
  have ha : AnalyticAt ℂ (c ∘ φ) z := ((c.regAt hc).comp hp).analyticAt
  apply ((hq c _ hs hm).comp (φ := c ∘ φ) (z := z) ha).congr
  filter_upwards [hp.continuousAt.eventually (c.open_source.eventually_mem hc)] with y hy
  simp only [Function.comp_apply,c.left_inv hy]

omit [FiniteDimensional ℂ V] in
/-- The disc may cross several smooth base charts. Horizontality is checked
at one point at a time by pulling the flag back in any available chart. -/
theorem horizontal_of_disc {X : Type} [TopologicalSpace X] [Plots X]
    {U : Set X} {q : X → Flag M} {φ : ℂ → X} {n : ℕ} (hq : ChartHorizontal U q)
    (hp : HolAt φ z) (hU : φ z ∈ U) (hd : HasDim (φ z) n) :
    Horizontal (fun y ↦ (q (φ y)).fil) z :=
  horizontal_of_plot hq hp hU hd

end DiscMetric
end Higgs.Plucker

namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Metric InnerProductSpace
attribute [local instance] FinitePatch.et FinitePatch.inc FinitePatch.sm
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {K : P.Shrink} (A : F.GriffithsPatch K)
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {φ : ℂ → K.patch.O.ratPt} {z : ℂ} {r : ℝ} {g : ℂ → ℝ}

/-- Comparison for the actual Griffiths weight on the smooth quotient.
A holomorphic test disc in this patch needs no chosen period lift. -/
theorem metric_disc_compare {c : ℂ} (hp : HolOn φ (closedBall c r))
    (hd : Set.MapsTo φ (closedBall c r) (A.domain h))
    (hg : ContinuousOn g (closedBall c r)) (hh : HarmonicOnNhd g (ball c r))
    (he : ∀ w ∈ sphere c r, -Real.log (A.metric h (φ w)) ≤ g w)
    (hz : z ∈ closedBall c r) : -Real.log (A.metric h (φ z)) ≤ g z := by
  refine pluckerMetric_disc_compare (B := A.D.flags h A.o.val) (F := A.D.flags h ∘ φ)
    ?_ (fun _ hw ↦ A.in_graph h (hd hw)) hg hh he hz
  exact fun w hw ↦ horizontal_of_disc (φ := φ) (q := A.D.flags h) (A.horizontal_flags h) (hp hw) (A.in_sheet h (hd hw))
    (K.patch.O.π.hasDim_an (φ w))

/-- For a punctured disc staying in this patch, no separate growth bound
or period lift is needed. The bound on the punctured disc does not assert
the existence of an algebraic extension across the boundary. -/
theorem metric_punctured_compare (hr : 0 < r)
    (hp : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → HolAt φ w)
    (hd : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → φ w ∈ A.domain h)
    (hg : ContinuousOn g (closedBall (0 : ℂ) r)) (hh : HarmonicOnNhd g (ball (0 : ℂ) r))
    (he : ∀ w ∈ sphere (0 : ℂ) r, -Real.log (A.metric h (φ w)) ≤ g w)
    (hz : z ∈ closedBall (0 : ℂ) r) (hn : z ≠ 0) : -Real.log (A.metric h (φ z)) ≤ g z := by
  refine pluckerMetric_punctured_compare (B := A.D.flags h A.o.val) (F := A.D.flags h ∘ φ)
    hr ?_ (fun w hw hw' ↦ A.in_graph h (hd w hw hw')) hg hh he hz hn
  exact fun w hw hw' ↦ horizontal_of_disc (φ := φ) (q := A.D.flags h) (A.horizontal_flags h) (hp w hw hw')
    (A.in_sheet h (hd w hw hw')) (K.patch.O.π.hasDim_an (φ w))

end SelectedFrame.GriffithsPatch

/-! ### Plücker frames at a puncture of a single-valued horizontal lift

The input here is a map into **flags**, not a map to the orbit space. We do
not fix a limiting flag or require that the image stay in one graph hood.
This does not supply single-valuedness at a boundary with monodromy.
-/
namespace Higgs.Plucker
open Metric
section Removable
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {F : ℂ → Flag M} {r : ℝ}

/-- Each fixed-vector energy is dominated by a value on the outer circle.
The potential, unlike the energy, has an a priori upper bound at the puncture. -/
theorem energy_punctured_max (hr : 0 < r)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → Horizontal (fun t ↦ (F t).fil) z) (v : V) :
    ∃ w : ℂ, ‖w‖ = r ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → (F z).energy v ≤ (F w).energy v := by
  obtain ⟨y,hy⟩ := exists_norm_eq ℂ hr.le
  have hs : (sphere (0 : ℂ) r).Nonempty := ⟨y,by simpa⟩
  have hc : ContinuousOn F (sphere (0 : ℂ) r) := by
    intro z hz
    have he : ‖z‖ = r := by simpa using hz
    exact (hf z (norm_pos_iff.mp (he.symm ▸ hr)) he.le).continuousAt.continuousWithinAt
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hs
    ((Flag.continuous_energy continuous_id (continuous_const (y := v))).comp_continuousOn hc)
  refine ⟨w,by simpa using hw,?_⟩
  rcases eq_or_ne v 0 with rfl|hv
  · simp
  have mono : ∀ A D : Flag M, A.energy v < D.energy v → A.potential v < D.potential v :=
    fun A _ h ↦ neg_lt_neg (Real.rpow_lt_rpow_of_neg (A.energy_pos hv) h
      (neg_neg_of_pos M.margin_pos))
  intro z hz hzr
  apply le_of_not_gt
  intro h
  apply (mono _ _ h).not_ge
  refine Lap.punct_max (u := fun t ↦ (F t).potential v)
    (fun t ht ht' ↦ ⟨(hf t ht ht').potential_good v hv,Flag.potential_nonpos hv _⟩) ?_ hz hzr
  intro t ht
  have hle : (F t).energy v ≤ (F w).energy v := hm (by simpa)
  rcases hle.eq_or_lt with he|hlt
  · exact le_of_eq (by simp only [Flag.potential,he])
  · exact (mono _ _ hlt).le

/-- Test all real matrix coefficients of an operator. This is a closed
embedding even though the product of coefficient spaces is not normed. -/
private theorem coeff_embedding (M : Model V) :
    IsClosedEmbedding (fun T : Op V ↦ fun x : V × V ↦ M.r x.1 (T x.2)) := by
  let L : Op V →ₗ[ℝ] (V × V → ℝ) := {
    toFun := fun T x ↦ M.r x.1 (T x.2)
    map_add' := fun T U ↦ by funext x; simp
    map_smul' := fun c T ↦ by funext x; simp }
  apply LinearMap.isClosedEmbedding_of_injective (f := L)
  apply LinearMap.ker_eq_bot.mpr
  intro T U h
  have eq (v w : V) : (M.h v (T w)).re = (M.h v (U w)).re := congrFun h (v,w)
  ext w
  apply M.ext_right
  intro v
  apply Complex.ext (eq v w)
  have e := eq v (Complex.I • w)
  simpa using e

/-- A bound for every vector's energy gives a compact enclosure of the
actual flags. The moving positive subspaces need not have a common basis. -/
theorem compact_of_energy_bound (C : V → ℝ) :
    ∃ K : Set (Flag M), IsCompact K ∧ ∀ Q : Flag M, (∀ v, Q.energy v ≤ C v) → Q ∈ K := by
  let D (i : ℤ) (v : V) := if i ∈ M.steps then C v / M.weight i else 0
  let E (i : ℤ) (x : V × V) := D i x.1 + D i x.2
  let R (i : ℤ) (x : V × V) := ∑ j ∈ Finset.Icc i M.hi, E j x
  have emb : IsClosedEmbedding (fun Q : Flag M ↦ fun i : ℤ ↦ fun x : V × V ↦
      M.r x.1 (Q.P i x.2)) :=
    (IsClosedEmbedding.piMap (ι := ℤ) (A := fun _ ↦ Op V) (B := fun _ ↦ V × V → ℝ)
      (f := fun _ ↦ fun T : Op V ↦ fun x : V × V ↦ M.r x.1 (T x.2))
      (fun _ ↦ coeff_embedding M)).comp Flag.embedding_P
  refine ⟨_,emb.isCompact_preimage (isCompact_pi_infinite fun i ↦
    isCompact_pi_infinite fun x ↦ isCompact_Icc (a := -(R i x)) (b := R i x)),?_⟩
  intro Q hQ i x
  have mass (j : ℤ) (v : V) : Q.mass j v ≤ D j v := by
    by_cases hj : j ∈ M.steps
    · rw [show D j v = C v / M.weight j by simp [D,hj], le_div_iff₀ (M.weight_pos hj), mul_comm]
      exact (Finset.single_le_sum (f := fun k ↦ M.weight k * Q.mass k v)
        (fun k hk ↦ mul_nonneg (M.weight_pos hk).le (Q.mass_nonneg k v)) hj).trans (hQ v)
    · simp [D,hj,Q.mass_outside hj]
  have bd (j : ℤ) : |M.r x.1 (Q.Q j x.2)| ≤ E j x := by
    have aux (c : ℝ) := Energy.grade_bound Q x.1 (Q.Q_mem j x.2) c
    have he := Q.mass_Q j x.2
    rw [← M.r_apply] at he
    have h₁ := mass j x.1
    have h₂ := mass j x.2
    have hn := Q.mass_nonneg j x.1
    dsimp [E]
    have ht := aux 1
    have hu := aux (-1)
    rcases sg_eq j with h|h <;> rw [h] at he ht hu <;>
      exact abs_le.mpr ⟨by linarith only [he,ht,hu,h₁,h₂,hn],by linarith only [he,ht,hu,h₁,h₂,hn]⟩
  have hp : Q.P i x.2 = ∑ j ∈ Finset.Icc i M.hi, Q.Q j x.2 := by
    rcases le_or_gt i M.hi with h|h
    · simpa [Flag.Q] using (tele_Icc h (fun j ↦ Q.P j x.2)).symm
    · simp [Q.P_large h, Finset.Icc_eq_empty_of_lt h]
  change M.r x.1 (Q.P i x.2) ∈ Set.Icc _ _
  rw [hp,map_sum]
  exact abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ bd j))

/-- In particular a punctured horizontal disc has a cluster flag, without
any assumed boundedness in a fixed marking. -/
theorem exists_cluster_flag (hr : 0 < r)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → Horizontal (fun t ↦ (F t).fil) z) :
    ∃ B : Flag M, MapClusterPt B (𝓝[≠] 0) F := by
  choose w _ hw using energy_punctured_max hr hf
  obtain ⟨K,hk,hm⟩ := compact_of_energy_bound (M := M) (fun v ↦ (F (w v)).energy v)
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ∈ K := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr)] with z hn hz
    exact hm _ (fun v ↦ hw v z hn (by simpa using hz))
  obtain ⟨B,_,hB⟩ := hk.exists_mapClusterPt (u := F) (f := 𝓝[≠] (0 : ℂ))
    (le_principal_iff.mpr (mem_map.mpr he))
  exact ⟨B,hB⟩

/- The centre of a lifted disc will approach a cluster flag, but need never
equal it. We therefore need a varying-centre version of the disc principle.
Use a *fixed* compact graph chart, so that both the Schwarz bound and the
separating potential tests are uniform in the moving centre. -/
private theorem pre_exit_bound {K : Set (Flag M)} (hk : IsCompact K) (hn : K ∈ 𝓝 B)
    (hsub : K ⊆ B.hood) {v : V} (hv : v ≠ 0) {b : ℝ} (hb : B.potential v < b) :
    ∀ᶠ p in (𝓝 B) ×ˢ (𝓝[>] (0 : ℝ)), ∀ G : ℂ → Flag M, G 0 = p.1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → Horizontal (fun t ↦ (G t).fil) z) →
      Set.MapsTo G (ball 0 p.2) K → ∀ w, ‖w‖ = p.2 → (G w).potential v < b := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  let U := {Q : Flag M | Q.potential v < a}
  have hu : IsOpen U := isOpen_lt (Flag.continuous_potential hv) continuous_const
  have hc := B.continuousOn_chart.mono hsub
  have hsep : B.chart B ∉ B.chart '' (K \ U) := by
    rintro ⟨Q,⟨hq,hq'⟩,he⟩
    exact hq' ((B.chart_injOn (hsub hq) B.mem_hood he).symm ▸ (show B ∈ U from ha))
  have hclosed := ((hk.diff hu).image_of_continuousOn (hc.mono Set.sdiff_subset)).isClosed
  obtain ⟨ε,hε,hsep'⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hsep
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * C * t < ε / 2 :=
    ((continuous_const.mul continuous_id).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨ρ,hρ,hρ'⟩ := (hsmall.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one))).exists
  have near : ∀ᶠ Q in 𝓝 B, dist (B.chart Q) (B.chart B) < ε / 2 :=
    (hc.continuousAt hn).eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [near.prod_mk ((Lap.tiny 0 ha' hρ'.1 hρ'.2.le one_pos).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)))] with p hp
  rcases hp with ⟨hnear,htiny,hd,hd'⟩
  intro G hG hg hgK
  refine htiny (fun t ↦ (G t).potential v)
    (fun z hz ↦ ⟨(hg z hz).potential_good v hv, Flag.potential_nonpos hv _⟩) ?_
  intro z hz
  have hs : DifferentiableOn ℂ (B.chart ∘ G) (ball 0 p.2) := fun t ht ↦
    ((hg t (le_trans (by simpa using (mem_ball.mp ht).le) hd')).analyticAt_chart
      (hsub (hgK ht))).differentiableAt.differentiableWithinAt
  have hbnd : Set.MapsTo (B.chart ∘ G) (ball 0 p.2) (closedBall ((B.chart ∘ G) 0) (2*C)) := by
    intro t ht
    rw [mem_closedBall, two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hC _ (hgK ht)) (hC _ (hgK (mem_ball_self hd))))
  have hin : z ∈ ball 0 p.2 := by simpa [hz] using mul_lt_of_lt_one_left hd hρ'.2
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs hbnd hin
  rw [dist_zero_right,hz,show 2*C / p.2 * (ρ * p.2) = 2*C*ρ by field_simp] at he
  rw [← hG] at hnear
  have hdist := (dist_triangle (B.chart (G z)) (B.chart (G 0)) (B.chart B)).trans_lt
    ((add_lt_add (he.trans_lt hρ) hnear).trans_eq (add_halves ε))
  exact le_of_lt (show G z ∈ U from by_contra fun bad ↦
    hsep' (mem_ball.mpr hdist) ⟨G z,⟨hgK hin,bad⟩,rfl⟩)

/-- Equicontinuity on the unit disc, uniform when the marked centre is
allowed to vary in a neighbourhood of `B`. -/
theorem horizontal_disc_near {U : Set (Flag M)} (hu : U ∈ 𝓝 B) :
    ∃ δ > (0 : ℝ), ∀ᶠ Q in 𝓝 B, ∀ G : ℂ → Flag M, G 0 = Q →
      (∀ z : ℂ, ‖z‖ ≤ 1 → Horizontal (fun t ↦ (G t).fil) z) → ∀ z, ‖z‖ ≤ δ → G z ∈ U := by
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds B).mem_iff.mp (inter_mem hu B.hood_mem_nhds)
  have hsub := hku.trans Set.inter_subset_right
  let T := {p : V × ℝ // p.1 ≠ 0 ∧ B.potential p.1 < p.2}
  let W (p : T) := {Q : Flag M | p.val.2 < Q.potential p.val.1}
  have hcover : frontier K ⊆ ⋃ p, W p := by
    intro Q hQ
    have hne : B ≠ Q := fun he ↦ hQ.2 (he ▸ mem_interior_iff_mem_nhds.mpr hn)
    obtain ⟨v,hv,h⟩ := Flag.exists_lt_energy hne
      (Flag.hood_close (hsub (hk.isClosed.frontier_subset hQ)))
    have hl : B.potential v < Q.potential v := neg_lt_neg
      (Real.rpow_lt_rpow_of_neg (B.energy_pos hv) h (neg_neg_of_pos M.margin_pos))
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    exact Set.mem_iUnion.mpr ⟨⟨(v,b),hv,hb⟩,hb'⟩
  obtain ⟨S,hS⟩ := (hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset).elim_finite_subcover
    W (fun p ↦ isOpen_lt continuous_const (Flag.continuous_potential p.property.1)) hcover
  obtain ⟨P,hP,D,hD,control⟩ := eventually_prod_iff.mp
    ((eventually_all_finite S.finite_toSet).mpr fun p _ ↦
      pre_exit_bound hk hn hsub p.property.1 p.property.2)
  obtain ⟨d,hd,hD'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hD
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min zero_lt_one hd)
  rw [lt_min_iff] at hδ'
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hP,interior_mem_nhds.mpr hn] with Q hPQ hQ
  intro G he hg z hz
  have hc : ContinuousOn G (closedBall 0 δ) := fun w hw ↦
    (hg w (le_trans (by simpa using hw) hδ'.1.le)).continuousAt.continuousWithinAt
  by_contra bad
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_closedBall
    (isOpen_interior (s := K)).isClosed_compl
  have hcmp := (isCompact_closedBall _ _).of_isClosed_subset hclosed Set.inter_subset_left
  obtain ⟨w,⟨hw,hw'⟩,hmin⟩ := hcmp.exists_isMinOn
    ⟨z,by simpa,fun hz' ↦ bad (hku (interior_subset hz')).1⟩ continuous_norm.continuousOn
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by rintro rfl; exact hw' (he.symm ▸ hQ))
  have hwd : ‖w‖ ≤ δ := by simpa using hw
  have hi : ball 0 ‖w‖ ⊆ closedBall 0 δ ∩ G ⁻¹' K := by
    intro t ht
    have hlt : ‖t‖ < ‖w‖ := by simpa using ht
    have htd : t ∈ closedBall (0 : ℂ) δ := by simpa using hlt.le.trans hwd
    exact ⟨htd, interior_subset (s := K) (by_contra fun h ↦ hlt.not_ge (hmin ⟨htd,h⟩))⟩
  have hcl := closure_minimal hi (hc.preimage_isClosed_of_isClosed isClosed_closedBall hk.isClosed)
  rw [closure_ball _ hw0.ne'] at hcl
  have hfr : G w ∈ frontier K := ⟨subset_closure (hcl (by simp : w ∈ closedBall 0 ‖w‖)).2,hw'⟩
  obtain ⟨p,hp,hpw⟩ := Set.mem_iUnion₂.mp (hS hfr)
  exact (control hPQ (hD' ⟨hw0,hwd.trans_lt hδ'.2⟩) p hp G he hg (fun _ ht ↦ (hi ht).2) w rfl).asymm hpw

/-- Any cluster flag is the limit. On a logarithmic disc about a sufficiently
small nonzero `z`, uniform control at the moving centre controls all of the
circle of radius `‖z‖`. A horizontal trap then fills the punctured interior. -/
theorem tendsto_of_cluster_flag (hr : 0 < r)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → Horizontal (fun t ↦ (F t).fil) z)
    (hc : MapClusterPt B (𝓝[≠] 0) F) : Tendsto F (𝓝[≠] 0) (𝓝 B) := by
  refine tendsto_def.mpr fun U hu ↦ ?_
  obtain ⟨K,hn,_,hku,htrap⟩ := Flag.exists_trap hu
  obtain ⟨δ,hδ,hd⟩ := horizontal_disc_near hn
  let c := Real.pi / δ
  have hc0 : 0 < c := div_pos Real.pi_pos hδ
  have hc' : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc0]
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ ‖z‖ ≤ r ∧ ‖z‖ * Real.exp c ≤ r := by
    have h : Continuous (fun z : ℂ ↦ ‖z‖ * Real.exp c) := continuous_norm.mul continuous_const
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
      mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds (ge_mem_nhds
        (show ‖(0 : ℂ)‖ * Real.exp c < r by simpa)))] with z hz hz' hz''
    exact ⟨hz,by simpa using hz',hz''⟩
  obtain ⟨z,hs,hz,hzr,hzc⟩ := ((mapClusterPt_iff_frequently.mp hc _ hd).and_eventually hnear).exists
  let f := fun t : ℂ ↦ z * Complex.exp (c * t)
  have ha (t : ℂ) : AnalyticAt ℂ f t :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  have hf0 : (F ∘ f) 0 = F z := by simp [f]
  have hg (t : ℂ) (ht : ‖t‖ ≤ 1) : Horizontal (fun u ↦ (F (f u)).fil) t := by
    have hft : ‖f t‖ ≤ r := by
      rw [show f t = z * Complex.exp (c * t) from rfl,norm_mul,Complex.norm_exp]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)) hzc
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,hc']
      exact mul_le_of_le_one_right hc0.le ht
    exact (hf (f t) (mul_ne_zero hz (Complex.exp_ne_zero _)) hft).comp (ha t)
  have hcircle (w : ℂ) (hw : ‖w‖ = ‖z‖) : F w ∈ K := by
    have h1 : ‖w / z‖ = 1 := by rw [norm_div,hw,div_self (norm_ne_zero_iff.mpr hz)]
    have hn : w / z ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
    let t := Complex.log (w / z) / (c : ℂ)
    have ht : ‖t‖ ≤ δ := by
      rw [show t = _ from rfl,norm_div,hc',div_le_iff₀ hc0,mul_comm δ,div_mul_cancel₀ _ hδ.ne']
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [Complex.log_re,h1,Real.log_one,abs_zero,zero_add,Complex.log_im]
      exact Complex.abs_arg_le_pi _
    have he : f t = w := by
      dsimp [f,t]
      rw [mul_div_cancel₀ _ (show (c : ℂ) ≠ 0 from by exact_mod_cast hc0.ne'),
        Complex.exp_log hn,mul_div_cancel₀ _ hz]
    have h := hs (F ∘ f) hf0 hg t ht
    simpa only [Function.comp_apply,he] using h
  change ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w ∈ U
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds _ (norm_pos_iff.mpr hz))] with w hw hw'
  exact hku (htrap ‖z‖ F (fun t hn ht ↦ hf t hn (ht.trans hzr)) hcircle w hw (by simpa using hw'))

/-- Once continuous at the centre, the graph columns extend analytically by
removability. The derivative still lies in the next filtration step, by
passing the projection identity to the limit. -/
theorem horizontal_at_of_punctured (hc : ContinuousAt F 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Horizontal (fun t ↦ (F t).fil) z) :
    Horizontal (fun t ↦ (F t).fil) 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ _
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), F z ∈ (F 0).hood := hc.eventually (F 0).hood_mem_nhds
  constructor
  · intro i
    exact hh.mono fun z hz ↦ (stepRank_eq hz i).le
  intro i v hv
  let s := fun t ↦ (F 0).graph (F t) i v
  have hp := hf.and (hh.filter_mono nhdsWithin_le_nhds)
  have ha : AnalyticAt ℂ s 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · exact hp.mono fun z hz ↦ (hz.1.section_graph hz.2 i v).hol.differentiableAt
    · exact ((Flag.continuousAt_graph (F 0).mem_hood i).comp hc).clm_apply continuousAt_const
  refine ⟨s,⟨ha,Eventually.of_forall fun _ ↦ Flag.graph_mem ..⟩,?_,?_⟩
  · dsimp [s]; rw [Flag.graph_self,(F 0).P_eq hv]
  intro a
  let u := fun t ↦ fderiv ℂ s t a
  have hu : ContinuousAt u 0 := ha.fderiv.continuousAt.clm_apply continuousAt_const
  have he : (fun t ↦ (F t).P (i - 1) (u t)) =ᶠ[𝓝[≠] 0] u :=
    hp.mono fun z hz ↦ (F z).P_eq (hz.1.fderiv_graph_mem hz.2 i v a)
  have hl : ContinuousAt (fun t ↦ (F t).P (i - 1) (u t)) 0 :=
    ((Flag.continuous_P _).continuousAt.comp hc).clm_apply hu
  apply ((F 0).mem_iff _).mpr
  exact tendsto_nhds_unique (hl.tendsto.mono_left nhdsWithin_le_nhds)
    ((hu.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

/-- Removable puncture for a single-valued horizontal flag. The new value is
unique; there is no regularity assumption on the old value at zero. -/
theorem exists_unique_horizontal_extension
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Horizontal (fun t ↦ (F t).fil) z) :
    ∃! B : Flag M, ∀ᶠ z in 𝓝 (0 : ℂ),
      Horizontal (fun t ↦ (Function.update F 0 B t).fil) z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  have h' : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r/2 → Horizontal (fun t ↦ (F t).fil) z := by
    intro z hz hzr
    exact h (show z ∈ ball (0 : ℂ) r by simpa using hzr.trans_lt (half_lt_self hr)) hz
  obtain ⟨B,hB⟩ := exists_cluster_flag (half_pos hr) h'
  have hc := continuousAt_update_same.mpr (tendsto_of_cluster_flag (half_pos hr) h' hB)
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Horizontal (fun t ↦ (Function.update F 0 B t).fil) z := by
    filter_upwards [hf,self_mem_nhdsWithin] with z hF hz
    apply hF.congr
    filter_upwards [eventually_ne_nhds (show z ≠ 0 from hz)] with t ht
    rw [Function.update_of_ne ht]
  refine ⟨B,?_,fun Q hQ ↦ tendsto_nhds_unique
    (continuousAt_update_same.mp (Horizontal.continuousAt (F := Function.update F 0 Q)
      hQ.self_of_nhds)) (continuousAt_update_same.mp hc)⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  rcases eq_or_ne z 0 with rfl|hn
  · exact horizontal_at_of_punctured hc he
  · exact hz hn

end Removable
end Higgs.Plucker

namespace SelectedFrame.Sheet
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc FinitePatch.sm
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {K : P.Shrink} (D : F.Sheet K)

/-- For a punctured disc in one sheet, extend the actual representative and
choose one affine Plücker chart valid even at the puncture. There is no
condition on `φ 0`: the centre of the period map is assigned by the limit,
not by evaluating the original map there. -/
theorem exists_punctured_periodData {φ : ℂ → K.patch.O.ratPt}
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HolAt φ z ∧ φ z ∈ D.c.target)
    {m : ℕ} (b : Basis (Fin m) ℂ V) :
    ∃ (B : Flag M) (E : PeriodData (Function.update (fun z ↦ F.period (K.j.pt (φ z)))
        0 (Quotient.mk _ B)) 0 B) (a : System.Index B m),
      E.flag = Function.update (D.period ∘ φ) 0 B ∧ ∀ z ∈ E.W,
        Horizontal (fun t ↦ (E.flag t).fil) z ∧ E.coordinate b z a ≠ 0 ∧
        ∀ j, HolAt (fun t ↦ E.coordinate b t j / E.coordinate b t a) z := by
  have hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Horizontal (fun t ↦ ((D.period ∘ φ) t).fil) z := by
    filter_upwards [hp] with z hz
    exact horizontal_of_disc (φ := φ) D.horizontal hz.1 hz.2 (K.patch.O.π.hasDim_an (φ z))
  obtain ⟨B,hh,_⟩ := exists_unique_horizontal_extension (F := D.period ∘ φ) hf
  let q := Function.update (D.period ∘ φ) 0 B
  have hq : q 0 = B := Function.update_self ..
  have hol : ∀ᶠ z in 𝓝 (0 : ℂ), HolAt q z :=
    hh.eventually_nhds.mono fun _ hz ↦ flag_horizontal_hol (F := q) hz
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ B.hood :=
    hol.self_of_nhds.continuousAt.eventually (by rw [hq]; exact B.hood_mem_nhds)
  obtain ⟨W,hs,ho,h0⟩ := mem_nhds_iff.mp
    (hh.and (hol.and (hb.and (eventually_nhdsWithin_iff.mp hp))))
  have rep (z : ℂ) (hz : z ∈ W) : Quotient.mk (MulAction.orbitRel G (Flag M)) (q z) =
      Function.update (fun t ↦ F.period (K.j.pt (φ t))) 0 (Quotient.mk _ B) z := by
    rcases eq_or_ne z 0 with rfl|hn
    · rw [hq,Function.update_self]
    · simp only [q,Function.update_of_ne hn,Function.comp_apply]
      exact D.lift ((hs hz).2.2.2 hn).2
  let E : PeriodData (Function.update (fun z ↦ F.period (K.j.pt (φ z))) 0 (Quotient.mk _ B))
      0 B := ⟨W,ho,h0,q,hq,fun _ hz ↦ (hs hz).2.1,fun _ hz ↦ (hs hz).2.2.1,rep⟩
  obtain ⟨U,a,hu,hz,hsub,ha⟩ := E.exists_pivot b
  exact ⟨B,⟨U,hu,hz,q,hq,fun _ ht ↦ E.hol _ (hsub ht),fun _ ht ↦ E.hood _ (hsub ht),
    fun _ ht ↦ E.represent _ (hsub ht)⟩,a,rfl,fun t ht ↦ ⟨(hs (hsub ht)).1,ha t ht⟩⟩

end SelectedFrame.Sheet

namespace Higgs.Plucker
variable {X B : Type} [TopologicalSpace X] [Plots X] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [FiniteDimensional ℂ B] {M : Model B}

/-- A common affine Plücker chart for actual bases of a varying flag. -/
def LocalPivot (q : X → Flag M) (x : X) {m : ℕ} (d : Basis (Fin m) ℂ B)
    (k : System.Index (q x) m) (t : X) : Prop :=
  let Q := q x
  q t ∈ Q.hood ∧ graphCoordinate d Q (q t) k ≠ 0 ∧
  (∀ p : ↥(jumps Q),
    (∃ e : Basis (Fin (stepRank Q p.val)) ℂ ((q t).fil p.val),
      ∀ i, (e i : B) = pivotFrame d k (q t) p i) ∧
    ∀ i (l : B →ₗ[ℂ] ℂ), HolAt (fun z ↦ l (pivotFrame d k (q z) p i)) t) ∧
  ∀ j, frameProduct d (pivotFrame d k (q t)) j =
      graphCoordinate d Q (q t) j / graphCoordinate d Q (q t) k ∧
    HolAt (fun z ↦ frameProduct d (pivotFrame d k (q z)) j) t

theorem exists_localPivot {q : X → Flag M} {x : X} (hh : ∀ᶠ y in 𝓝 x, HolAt q y)
    {m : ℕ} (d : Basis (Fin m) ℂ B) : ∃ k, ∀ᶠ t in 𝓝 x, LocalPivot q x d k t := by
  have hf := hh.self_of_nhds
  obtain ⟨k,hk⟩ := exists_graphCoordinate_ne (q x).mem_hood d
  have hn := ((hol_graphCoordinate (q x).mem_hood d k).comp hf).continuousAt.eventually_ne hk
  refine ⟨k,?_⟩
  filter_upwards [hf.continuousAt.eventually (Flag.hood_mem_nhds _),hn.eventually_nhds,hh]
    with t ht hn' hol
  have ha : graphCoordinate d (q x) (q t) k ≠ 0 := hn'.self_of_nhds
  refine ⟨ht,ha,fun p ↦ ?_,fun j ↦ ⟨pivotFrame_eval ha j,?_⟩⟩
  · obtain ⟨e,he,_⟩ := pivotFrame_basis ht ha p
    have hm : minor d (graphFrame (q x) (q t) p.val) (k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ _)
    exact ⟨⟨e,he⟩,fun i l ↦ (hol_stepFrame_entry ht (jumpStep p).property hm i l).comp hol⟩
  · have hc (j) := (hol_graphCoordinate ht d j).comp hol
    apply ((hc j).div (hc k) ha).congr
    filter_upwards [hn'] with w hw
    exact (pivotFrame_eval hw j).symm

end Higgs.Plucker

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

/-- Effective filtration on the actual descended frame covering. The auxiliary
normed space is held fixed, even if the chart used to read a frame changes. -/
def markedFil (y : r.V) : Fil B := fun p ↦
  ((effective F.C h (r.representative y)).step p).comap a.toLinearMap

/-- The polarization includes the Tate sign, but is independent of the chosen
normed model of the reference fibre. -/
def markedPairing (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (y : r.V) :=
  PureFrameTate.pairing F.C b (r.representative y)

private theorem frame_index_mem (y : r.V) :
    F.C.Z.proj (r.representative y) ∈ F.A (F.C.Z.indexAt (F.C.Z.proj (r.representative y))) := by
  have hy := F.C.Z.mem_baseSet_at (F.C.Z.proj (r.representative y))
  rw [F.C.base] at hy
  exact hy

/-- A single period domain, fixed by the polarization in the starting frame. -/
def markedModel (y : r.V) : Model B :=
  let Z := r.representative y
  let i := F.C.Z.indexAt (F.C.Z.proj Z)
  localModel (a.trans (PureFrameGrading.coord b F.C i Z)) (F.q i (F.C.Z.proj Z))
    (h.preserves i _ (r.frame_index_mem y))

theorem markedModel_form (y : r.V) (u v : B) :
    (r.markedModel h a y).h u v = r.markedPairing b y (a u) (a v) := rfl

/-- Equality of polarizations suffices to stay in the starting domain. No
coordinate identification between two varying centralizers is assumed. -/
theorem marked_positive {x y : r.V} (he : r.markedPairing b x = r.markedPairing b y) :
    (r.markedModel h a x).Positive (r.markedFil h a y) := by
  obtain ⟨ht,hb⟩ := step_bounds F.C h (r.representative y)
  refine ⟨fun i j hij ↦ Submodule.comap_mono ((effective F.C h _).step_antitone hij),?_,?_,?_⟩
  · change ((effective F.C h (r.representative y)).step 0).comap a.toLinearMap = ⊤
    rw [ht,Submodule.comap_top]
  · change ((effective F.C h (r.representative y)).step (2 * width M + 1)).comap a.toLinearMap = ⊥
    rw [hb,Submodule.comap_bot,a.ker]
  · intro i v hv hn hz
    rw [r.markedModel_form,he]
    have hp := PureFrameTate.polarized F.C h (r.representative y)
    refine hp.pos (i := i) ?_ (a.map_ne_zero_iff.mpr hn)
    rw [← hp.grade_eq]
    refine ⟨hv,?_⟩
    intro w hw
    obtain ⟨u,rfl⟩ := a.surjective w
    have hu := hz u hw
    rw [r.markedModel_form,he] at hu
    exact hu

omit [FiniteDimensional ℂ B] in
/-- Read a whole germ on the descended covering in *one* chart. The arbitrary
choice `representative` need not be continuous: use the continuous comparison
on the pullback and use arrow invariance to return to the chosen representative.
In particular the linear coordinate on the reference space is fixed on the germ. -/
theorem exists_marked_chart (y : r.V) :
    ∃ (i : J.obj.ratPt) (ψ : P.O.ratPt → J.obj.ratPt) (D : Set P.O.ratPt)
      (Z : F.C.Z.TotalSpace), IsOpen D ∧ r.v y ∈ D ∧ Set.MapsTo ψ D (F.A i) ∧
      ChartHorizontal D (F.q i ∘ ψ) ∧
      ∀ᶠ w in 𝓝 y, r.markedPairing b w = r.markedPairing b y ∧
        r.markedFil h a w = localFil (a.trans (PureFrameGrading.coord b F.C i Z))
          (F.q i (ψ (r.v w))) := by
  obtain ⟨u,hu⟩ := F.B.onto (r.v y)
  rw [F.base] at hu
  let i := P.v.pt u
  obtain ⟨c,huc,he,hs⟩ := (P.g.holIsoAt_pt u).exists_chart_subset
    (((F.opened i).preimage (P.v.continuous_pt _)).mem_nhds (F.mem i))
  have hy : r.v y ∈ c.target := by rw [← hu,← he]; exact c.map_source huc
  let ψ := P.v.pt ∘ c.symm
  have hm : Set.MapsTo ψ c.target (F.A i) := fun _ hz ↦ hs (c.map_target hz)
  have hq : HolOn (F.q i) (F.A i) := by
    rw [F.eq]
    exact fun _ hz ↦ ((L (f.pt i)).hol_extend (F.sub i hz)).comp (f.regAt_pt _)
  have ha : HolOn ψ c.target := fun _ hz ↦ (P.v.regAt_pt _).comp (c.symm_regAt hz)
  let U := r.v ⁻¹' c.target
  let y₀ : U := ⟨y,hy⟩
  let x : U → P.T.ratPt := fun w ↦ c.symm (r.v w.val)
  have hx (w : U) : r.v w.val = F.B.base (x w) := by
    rw [F.base,← he]; exact (c.right_inv w.property).symm
  let z : U → F.C.Z.TotalSpace := fun w ↦ (r.comparison.fiber (x w) ⟨w.val,hx w⟩).val
  have hz (w : U) : F.C.Z.proj (z w) = ψ (r.v w.val) := by
    have e : F.C.Z.proj (z w) = F.B.obj (x w) :=
      (r.comparison.fiber (x w) ⟨w.val,hx w⟩).property
    rw [e,F.obj]; rfl
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun w ↦
    ((c.symm_regAt w.property).continuousAt.comp r.hv.continuous.continuousAt).comp
      continuous_subtype_val.continuousAt
  have cz : Continuous z := r.comparison.cont.comp
    ((cx.prodMk continuous_subtype_val).subtype_mk hx)
  have hi (w : U) : F.C.Z.proj (z w) ∈ F.A i := by rw [hz]; exact hm w.property
  have hp (w : U) : r.markedPairing b w.val = PureFrameTate.pairing F.C b (z w) :=
    r.invariant _ (fun t v e ↦ (PureFrameTate.arrow F.C h t v e).2) (x w) _ (hx w)
  refine ⟨i,ψ,c.target,z y₀,c.open_target,hy,hm,
    ChartHorizontal.comp (F.horizontal i) (F.opened i) hq ha hm,?_⟩
  have hmap : map Subtype.val (𝓝 y₀) = 𝓝 y :=
    (map_nhds_subtype_val y₀).trans ((c.open_target.preimage r.hv.continuous).nhdsWithin_eq hy)
  rw [← hmap,eventually_map]
  have hflat := (IsLocallyConstant.iff_eventually_eq _).mp (flat_pairing F.C h) (z y₀)
  filter_upwards [cz.continuousAt.eventually hflat,
    cz.continuousAt.eventually (coord_germ (b := b) F.C i (z y₀) (hi y₀))] with w hw hc
  refine ⟨(hp w).trans (hw.trans (hp y₀).symm),?_⟩
  have eg : effective F.C h (r.representative w.val) = effective F.C h (z w) :=
    r.invariant _ (fun t v e ↦ (PureFrameTate.arrow F.C h t v e).1) (x w) _ (hx w)
  funext p
  apply Submodule.ext
  intro v
  change a v ∈ (effective F.C h (r.representative w.val)).step p ↔ _
  rw [eg,mem_step F.C h i (z w) (hi w),hz w,hc]
  rfl

include h in
theorem markedPairing_flat : IsLocallyConstant (r.markedPairing b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := r.exists_marked_chart h (identify F.i₀ F.C b r.b) y
  exact he.mono fun _ hw ↦ hw.1

/-- A continuous marking above a holomorphic plot gives the horizontal effective
filtration, without assuming a continuous family of representatives. -/
theorem marked_horizontal_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Plots E] [IsHolModel E] {σ : E → r.V} {z : E}
    (hc : ContinuousAt σ z)
    (hp : HolAt (r.v ∘ σ) z) : Horizontal (r.markedFil h a ∘ σ) z := by
  classical
  obtain ⟨i,ψ,D,Z,ho,hy,hm,hh,he⟩ := r.exists_marked_chart h a (σ z)
  let x (t : E) := if r.v (σ t) ∈ D then ψ (r.v (σ t)) else i
  have hx (t : E) : x t ∈ F.A i := by
    unfold x
    split
    · exact hm ‹_›
    · exact F.mem i
  have hd : ∀ᶠ t in 𝓝 z, r.v (σ t) ∈ D := hp.continuousAt.eventually (ho.eventually_mem hy)
  have hF : Horizontal (fun t ↦ (F.q i (x t)).fil) z := by
    apply (horizontal_of_plot (φ := r.v ∘ σ) hh hp hy (P.O.π.hasDim_an _)).congr
    filter_upwards [hd] with t ht
    simp only [x,ite_eq_left ht,Function.comp_apply]
  have hv := local_variation (a.trans (PureFrameGrading.coord b F.C i Z))
    (F := F.q i ∘ x) (fun t ↦ h.preserves i _ (hx t)) hF
  apply hv.2.1.congr
  filter_upwards [hd,hc.eventually he] with t ht ht'
  simp only [Function.comp_apply,x,ite_eq_left ht,ht'.2]

/-- No sheet or atlas lift is part of the input to the marked period map.
Continuity in the actual frame covering and holomorphy downstairs suffice. -/
theorem marked_horizontal {σ : ℂ → r.V} {z : ℂ} (hc : ContinuousAt σ z)
    (hp : HolAt (r.v ∘ σ) z) : Horizontal (r.markedFil h a ∘ σ) z :=
  r.marked_horizontal_plot h a hc hp

variable {ρ s : ℝ} {φ : ℂ → P.O.ratPt}

/-- One positive meridian fixing the specified frame is the exact test for a
single-valued marking over the punctured disc. No global deck action is used. -/
theorem meridian_iff_frame (hc : ContinuousOn φ (punctured ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (u : r.v ⁻¹' {φ s}) :
    r.hv.monodromy (.mk (transverseCircle hc hs hsρ)) u = u ↔
      ∃ σ : ℂ → r.V, ContinuousOn σ (punctured ρ) ∧ σ s = u.val ∧
        ∀ t ∈ punctured ρ, r.v (σ t) = φ t := by
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
  let : LocallyPathConnectedSpace (punctured ρ) := Disc.locallyPathConnected ρ
  let d : C(↥(punctured ρ),P.O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  let o := Disc.point hs hsρ
  let τ := (r.hv.monodromyPerm (d o)).comp (FundamentalGroup.map d o)
  let g := FundamentalGroup.fromPath (.mk (Disc.generator hs hsρ))
  change τ g u = u ↔ _
  have iff : τ g u = u ↔ ∃ l : C(↥(punctured ρ),r.V), l o = u.val ∧
      ∀ t, r.v (l t) = d t := by
    rw [← fixed_iff_based_lift (t := o) r.hv d u]
    refine ⟨fun e γ ↦ ?_,fun e ↦ e g⟩
    obtain ⟨k,hk⟩ := Disc.exists_zpow hs hsρ γ
    change τ γ u = u
    rw [hk,map_zpow]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self e k
  rw [iff]
  constructor
  · rintro ⟨l,hl,he⟩
    let σ : ℂ → r.V := Function.extend Subtype.val l (fun _ ↦ u.val)
    have eq (t : punctured ρ) : σ t.val = l t := Subtype.val_injective.extend_apply _ _ _
    refine ⟨σ,?_,(eq o).trans hl,fun t ht ↦ (congrArg r.v (eq ⟨t,ht⟩)).trans (he _)⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show (punctured ρ).domRestrict σ = ⇑l from funext eq]
    exact l.continuous
  · rintro ⟨σ,hc',hb,he⟩
    exact ⟨⟨_,continuousOn_iff_continuous_domRestrict.mp hc'⟩,hb,fun t ↦ he _ t.property⟩

/-- The frame is defined only on the punctured disc; the *effective flag* is
horizontal on the full disc. In particular neither a value of the base map nor
a genuine frame over the puncture is asserted. -/
structure MarkedDisc (φ : ℂ → P.O.ratPt) (ρ s : ℝ) (y : r.V) where
  frame : ℂ → r.V
  continuous : ContinuousOn frame (punctured ρ)
  based : frame s = y
  covers : ∀ t ∈ punctured ρ, r.v (frame t) = φ t
  flag : ℂ → Flag (r.markedModel h a y)
  filtration : ∀ t ∈ punctured ρ, (flag t).fil = r.markedFil h a (frame t)
  horizontal : ∀ t : ℂ, ‖t‖ < ρ → Horizontal (fun w ↦ (flag w).fil) t

/-- Analytic extension costs no extra hypothesis beyond the *topological*
meridian test. The disc need not stay in a single chart of the finite patch. -/
theorem markedDisc_iff (hp : HolOn φ (punctured ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (u : r.v ⁻¹' {φ s}) :
    Nonempty (r.MarkedDisc h a φ ρ s u.val) ↔
      r.hv.monodromy (.mk (transverseCircle hp.continuousOn hs hsρ)) u = u := by
  classical
  rw [r.meridian_iff_frame]
  constructor
  · rintro ⟨E⟩
    exact ⟨E.frame,E.continuous,E.based,E.covers⟩
  rintro ⟨σ,hc,hb,he⟩
  have ho : IsOpen (punctured ρ) := isClosed_singleton.isOpen_compl.inter
    (isOpen_lt continuous_norm continuous_const)
  have hy (t : ℂ) (ht : t ∈ punctured ρ) : r.markedPairing b u.val = r.markedPairing b (σ t) := by
    let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp hc)).apply_eq_of_preconnectedSpace
      (Disc.point hs hsρ) ⟨t,ht⟩
  let q : ℂ → Flag (r.markedModel h a u.val) := fun t ↦
    if ht : t ∈ punctured ρ then ⟨_,r.marked_positive h a (hy t ht)⟩
    else ⟨_,r.marked_positive h a rfl⟩
  have eq (t : ℂ) (ht : t ∈ punctured ρ) : (q t).fil = r.markedFil h a (σ t) := by
    simp only [q,dite_eq_left ht]
  have hh (t : ℂ) (ht : t ∈ punctured ρ) : Horizontal (fun w ↦ (q w).fil) t := by
    have hd : HolAt (r.v ∘ σ) t := (hp ht).congr
      ((ho.eventually_mem ht).mono fun w hw ↦ (he w hw).symm)
    exact (r.marked_horizontal h a (ho.continuousOn_iff.mp hc ht) hd).congr
      ((ho.eventually_mem ht).mono fun w hw ↦ (eq w hw).symm)
  have hf : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Horizontal (fun w ↦ (q w).fil) t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (hs.trans hsρ))] with t ht hρ
    exact hh t ⟨ht,by simpa using hρ⟩
  obtain ⟨Q,hQ,_⟩ := exists_unique_horizontal_extension (F := q) hf
  refine ⟨σ,hc,hb,he,Function.update q 0 Q,?_,?_⟩
  · intro t ht
    rw [Function.update_of_ne ht.1,eq t ht]
  · intro t ht
    rcases eq_or_ne t 0 with rfl|hn
    · exact hQ.self_of_nhds
    apply (hh t ⟨hn,ht⟩).congr
    filter_upwards [eventually_ne_nhds hn] with w hw
    rw [Function.update_of_ne hw]

/-- The obstruction expressed in the very transport representation of the
selected window. It detects extension **with the marking**, not the possible
extension of a flag whose marking has nontrivial stabilizer. -/
theorem markedDisc_iff_monodromy (hp : HolOn φ (punctured ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (p : Path r.o (φ s)) :
    (∀ u : r.v ⁻¹' {φ s}, Nonempty (r.MarkedDisc h a φ ρ s u.val)) ↔
      Disc.monodromy r.monodromy hp.continuousOn hs hsρ p = 1 := by
  rw [Disc.monodromy_eq_one_iff]
  simp only [r.markedDisc_iff h a hp hs hsρ]
  exact ((r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains r.x _).trans (Window.monodromy_change r.hv p _)).symm

namespace MarkedDisc
variable {r h a} {y : r.V} (E : r.MarkedDisc h a φ ρ s y)

theorem hol {t : ℂ} (ht : ‖t‖ < ρ) : HolAt E.flag t := by
  apply flag_horizontal_hol
  exact ((isOpen_lt continuous_norm continuous_const).eventually_mem ht).mono E.horizontal

/-- Uniqueness uses the specified initial frame, first on the punctured disc
by covering theory, then at the centre by continuity of the polarized flag. -/
theorem flag_unique (D : r.MarkedDisc h a φ ρ s y) (hs : 0 < s) (hsρ : s < ρ) :
    Set.EqOn E.flag D.flag (Metric.ball 0 ρ) := by
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
  have e := r.hv.eq_of_comp_eq (continuousOn_iff_continuous_domRestrict.mp E.continuous)
    (continuousOn_iff_continuous_domRestrict.mp D.continuous)
    (funext fun t ↦ (E.covers t.val t.property).trans (D.covers t.val t.property).symm)
    (Disc.point hs hsρ) (E.based.trans D.based.symm)
  have eq (t : ℂ) (ht : t ∈ punctured ρ) : E.flag t = D.flag t := by
    have ef : E.frame t = D.frame t := congrFun e ⟨t,ht⟩
    have he : (E.flag t).fil = (D.flag t).fil := by rw [E.filtration t ht,D.filtration t ht,ef]
    generalize E.flag t = v, D.flag t = w at he ⊢
    cases v; cases w; congr
  intro t ht
  rcases eq_or_ne t 0 with rfl|hne
  · have h₀ : ‖(0 : ℂ)‖ < ρ := by simpa using ht
    have hg : E.flag =ᶠ[𝓝[≠] (0 : ℂ)] D.flag := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (hs.trans hsρ))] with t ht hρ
      exact eq t ⟨ht,by simpa using hρ⟩
    exact tendsto_nhds_unique (((E.hol h₀).continuousAt.continuousWithinAt
      (s := {0}ᶜ)).tendsto.congr' hg) (D.hol h₀).continuousAt.continuousWithinAt.tendsto
  · exact eq t ⟨hne,by simpa using ht⟩

/-- A single pivot gives holomorphic, normalized bases of the moving
subspaces and actual determinant products across the puncture. -/
def Pivot {m : ℕ} (d : Basis (Fin m) ℂ B) (k : System.Index (E.flag 0) m) (t : ℂ) : Prop :=
  LocalPivot E.flag 0 d k t

theorem exists_pivot (hρ : 0 < ρ) {m : ℕ} (d : Basis (Fin m) ℂ B) :
    ∃ k, ∀ᶠ t in 𝓝 (0 : ℂ), E.Pivot d k t := by
  apply exists_localPivot _ d
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with t ht
  exact E.hol (by simpa using ht)

end MarkedDisc

/-- Specialize to an actual normed model and basis of the centralizer. A
trivial disc representation constructs the extended Plücker frame for *each*
initial marking, without a preselected period lift, sheet, or pivot. -/
theorem exists_meridian_plucker (hp : HolOn φ (punctured ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (p : Path r.o (φ s)) (hm : Disc.monodromy r.monodromy hp.continuousOn hs hsρ p = 1)
    (u : r.v ⁻¹' {φ s}) :
    let a₀ := identify F.i₀ F.C b r.b
    let d := finBasis ℂ (chartSpace G b F.A F.q F.i₀)
    ∃ (E : r.MarkedDisc h a₀ φ ρ s u.val)
      (k : System.Index (E.flag 0) (finrank ℂ (chartSpace G b F.A F.q F.i₀))),
      ∀ᶠ t in 𝓝 (0 : ℂ), E.Pivot d k t := by
  obtain ⟨E⟩ := (r.markedDisc_iff_monodromy h (identify F.i₀ F.C b r.b) hp hs hsρ p).mpr hm u
  exact ⟨E,E.exists_pivot (hs.trans hsρ) (finBasis ℂ _)⟩

end SelectedFrame.Restriction

/-! ### Joint removal along hyperplane arrangements

A transverse limit alone does not give a holomorphic family of limits. A compact
horizontal trap around the limit controls a whole tube of nearby normal circles.
We recover joint analyticity of the graph columns by analytic division and pass
Griffiths transversality to the divisor, including at multiple intersections.
-/
namespace Higgs.Plucker
open Metric
section Crossing
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {U : Set E} {F : E → Flag M} {q : E →L[ℂ] ℂ} {v x : E}

private theorem off_kernel_dense (hq : q ≠ 0) : Dense {y | q y ≠ 0} := by
  intro y
  rw [mem_closure_iff_frequently]
  by_contra hn
  have he : (⇑q) =ᶠ[𝓝 y] fun _ ↦ 0 := (not_frequently.mp hn).mono fun _ h ↦ not_ne_iff.mp h
  exact hq ((q.fderiv (x := y)).symm.trans
    ((he.fderiv_eq (𝕜 := ℂ)).trans (fderiv_const_apply ..)))

/-- The limit is taken in the actual polarized flag space, not its compact dual. -/
private theorem normal_limit (ho : IsOpen U)
    (hf : ∀ y ∈ U, q y ≠ 0 → Horizontal (fun w ↦ (F w).fil) y)
    (hv : q v = 1) (hx : x ∈ U) (hxq : q x = 0) :
    ∃ B, Tendsto (fun t : ℂ ↦ F (x + t • v)) (𝓝[≠] 0) (𝓝 B) := by
  let l (t : ℂ) := x + t • v
  have ha (t : ℂ) : AnalyticAt ℂ l t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hl : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ U := (ha 0).continuousAt.eventually
    (ho.eventually_mem (by simpa [l]))
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Horizontal (fun w ↦ (F (l w)).fil) t := by
    filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds] with t ht hu
    have hn : q (l t) ≠ 0 := by simpa [l,hxq,hv] using (show t ≠ 0 from ht)
    exact (hf _ hu hn).comp (ha t)
  obtain ⟨B,hB,_⟩ := exists_unique_horizontal_extension (F := F ∘ l) h
  exact ⟨B,continuousAt_update_same.mp
    (Horizontal.continuousAt (F := Function.update (F ∘ l) 0 B) hB.self_of_nhds)⟩

/-- If the assigned values on a hyperplane are the transverse limits, they are
jointly continuous. No uniform convergence or fixed graph chart is assumed. -/
theorem continuous_across_kernel (ho : IsOpen U)
    (hf : ∀ y ∈ U, q y ≠ 0 → Horizontal (fun w ↦ (F w).fil) y)
    (hv : q v = 1) (hl : ∀ y ∈ U, q y = 0 →
      Tendsto (fun t : ℂ ↦ F (y + t • v)) (𝓝[≠] 0) (𝓝 (F y))) : ContinuousOn F U := by
  apply ho.continuousOn_iff.mpr
  intro x hx
  by_cases he : q x = 0
  · refine tendsto_def.mpr fun W hw ↦ ?_
    obtain ⟨K,hk,hc,hsub,trap⟩ := Flag.exists_trap hw
    let L (p : E × ℂ) := p.1 + p.2 • v
    have hL : Continuous L := continuous_fst.add (continuous_snd.smul continuous_const)
    have hu : ∀ᶠ t in 𝓝 (0 : ℂ), L (x,t) ∈ U :=
      (hL.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
        (ho.eventually_mem (by simpa [L]))
    have hb : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → F (L (x,t)) ∈ interior K :=
      eventually_nhdsWithin_iff.mp ((hl x hx he).eventually (interior_mem_nhds.mpr hk))
    obtain ⟨r,hr,h⟩ := (nhds_basis_closedBall.eventually_iff.mp (hu.and hb))
    have h1 : ({x} : Set E) ×ˢ closedBall (0 : ℂ) r ⊆ L ⁻¹' U := by
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      change y = x at hy
      subst y
      exact (h ht).1
    obtain ⟨A,_,hA,_,hAx,hAr,hAU⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall _ _) (ho.preimage hL) h1
    let N := interior ((F ∘ L) ⁻¹' interior K)
    have h2 : ({x} : Set E) ×ˢ sphere (0 : ℂ) r ⊆ N := by
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      change y = x at hy
      subst y
      have ht' : ‖t‖ = r := by simpa using ht
      have hn : t ≠ 0 := norm_pos_iff.mp (ht'.symm ▸ hr)
      have htf := h (show t ∈ closedBall (0 : ℂ) r by simpa using ht'.le)
      have hq : q (L (x,t)) ≠ 0 := by simpa [L,he,hv] using hn
      exact mem_interior_iff_mem_nhds.mpr
        (((hf _ htf.1 hq).continuousAt.comp hL.continuousAt).preimage_mem_nhds
          (isOpen_interior.mem_nhds (htf.2 hn)))
    obtain ⟨D,_,hD,_,hDx,hDr,hDK⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere _ _) isOpen_interior h2
    let p (y : E) := y - q y • v
    have hp : Tendsto p (𝓝 x) (𝓝 x) := by
      have hpx : p x = x := by simp [p,he]
      have cp : Continuous p := continuous_id.sub (q.continuous.smul continuous_const)
      simpa only [hpx] using (cp.continuousAt (x := x)).tendsto
    have hq : ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ r :=
      q.continuous.continuousAt.norm.eventually (ge_mem_nhds (by simpa [he]))
    change ∀ᶠ y in 𝓝 x, F y ∈ W
    filter_upwards [hp.eventually (hA.eventually_mem (hAx rfl)),
      hp.eventually (hD.eventually_mem (hDx rfl)),hq,ho.eventually_mem hx] with y ha hd hqy hy
    have hpq (t : ℂ) : q (L (p y,t)) = t := by simp [p,L,hv]
    have hg (t : ℂ) (hn : t ≠ 0) (ht : ‖t‖ ≤ r) :
        Horizontal (fun u ↦ (F (L (p y,u))).fil) t := by
      have hyu : L (p y,t) ∈ U := hAU (a := (p y,t)) ⟨ha,hAr (by simpa using ht)⟩
      have hal : AnalyticAt ℂ (fun u : ℂ ↦ L (p y,u)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact (hf _ hyu (by rwa [hpq])).comp (φ := fun u : ℂ ↦ L (p y,u)) hal
    have htrap := trap r (fun t ↦ F (L (p y,t))) hg (fun t ht ↦
      interior_subset (show F (L (p y,t)) ∈ interior K from
        interior_subset (s := (F ∘ L) ⁻¹' interior K) (hDK (a := (p y,t)) ⟨hd,hDr (by simpa using ht)⟩)))
    apply hsub
    by_cases h0 : q y = 0
    · apply hc.isClosed.mem_of_tendsto (hl y hy h0)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds (0 : ℂ) hr)] with t hn ht
      simpa [L,p,h0] using htrap t hn (by simpa using ht)
    · simpa [L,p] using htrap (q y) h0 hqy
  · exact (hf x hx he).continuousAt

variable [FiniteDimensional ℂ E]

/-- Analyticity of a continuous vector-valued map across a hyperplane. The
analytic quotient given by division agrees even on the omitted hyperplane. -/
private theorem analytic_across_kernel {g : E → V} (hq : q ≠ 0) (he : q x = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (ha : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, AnalyticAt ℂ g y) : AnalyticAt ℂ g x := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hb : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x, ‖g y‖ ≤ (‖g x‖ + 1) * ‖q y‖ ^ (-(0 : ℝ)) := by
    simp only [neg_zero,Real.rpow_zero,mul_one]
    exact (hc.self_of_nhds.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,heq⟩ := Deng.extend_of_analyticAt_smul (q.analyticAt _) he
    (by rwa [q.fderiv]) (Deng.analyticAt_smul_of_rpow (q.analyticAt _) ha zero_lt_one hb)
  apply hd.congr
  filter_upwards [hc,hd.eventually_analyticAt,(eventually_nhdsWithin_iff.mp heq).eventually_nhds]
    with y hy hd' he'
  have : (𝓝[{z | q z ≠ 0}] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (off_kernel_dense hq y)
  have eq : d =ᶠ[𝓝[{z | q z ≠ 0}] y] g := eventually_nhdsWithin_iff.mpr he'
  exact tendsto_nhds_unique (hd'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hy.tendsto.mono_left nhdsWithin_le_nhds).congr' eq.symm)

/-- Joint Griffiths transversality at a filled hyperplane follows by projecting
analytic graph derivatives to the next filtration step on the dense open. -/
theorem horizontal_across_kernel (hq : q ≠ 0) (ho : IsOpen U) (hc : ContinuousOn F U)
    (hf : ∀ y ∈ U, q y ≠ 0 → Horizontal (fun w ↦ (F w).fil) y) (hx : x ∈ U) :
    Horizontal (fun w ↦ (F w).fil) x := by
  by_cases he : q x = 0
  · have hcont := ho.continuousOn_iff.mp hc hx
    have hh := hcont.eventually (F x).hood_mem_nhds
    have hu := ho.eventually_mem hx
    have hd : (𝓝[{y | q y ≠ 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (off_kernel_dense hq x)
    have hreg : ∀ᶠ y in 𝓝[{y | q y ≠ 0}] x,
        Horizontal (fun w ↦ (F w).fil) y ∧ F y ∈ (F x).hood := by
      filter_upwards [self_mem_nhdsWithin,(hu.and hh).filter_mono nhdsWithin_le_nhds] with y hy hm
      exact ⟨hf y hm.1 hy,hm.2⟩
    constructor
    · intro p
      exact hh.mono fun _ h ↦ (stepRank_eq h p).le
    intro p w hw
    let s := fun y ↦ (F x).graph (F y) p w
    have ha : AnalyticAt ℂ s x := by
      apply analytic_across_kernel hq he _ (hreg.mono fun _ h ↦ (h.1.section_graph h.2 p w).hol)
      filter_upwards [hu,hh] with y hy hy'
      exact ((Flag.continuousAt_graph hy' p).comp (ho.continuousOn_iff.mp hc hy)).clm_apply continuousAt_const
    refine ⟨s,⟨ha,Eventually.of_forall fun _ ↦ Flag.graph_mem ..⟩,?_,?_⟩
    · dsimp [s]; rw [Flag.graph_self,(F x).P_eq hw]
    intro a
    let u := fun y ↦ fderiv ℂ s y a
    have hv : ContinuousAt u x := ha.fderiv.continuousAt.clm_apply continuousAt_const
    have heq : (fun y ↦ (F y).P (p - 1) (u y)) =ᶠ[𝓝[{y | q y ≠ 0}] x] u :=
      hreg.mono fun y h ↦ (F y).P_eq (h.1.fderiv_graph_mem h.2 p w a)
    have hl : ContinuousAt (fun y ↦ (F y).P (p - 1) (u y)) x :=
      ((Flag.continuous_P _).continuousAt.comp hcont).clm_apply hv
    apply ((F x).mem_iff _).mpr
    exact tendsto_nhds_unique (hl.tendsto.mono_left nhdsWithin_le_nhds)
      ((hv.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  · exact hf _ hx he

/-- A single-valued horizontal period map on the complement of a hyperplane
extends on the entire original open set, with no shrinking along the divisor. -/
theorem extend_kernel (hq : q ≠ 0) (ho : IsOpen U)
    (hf : ∀ y ∈ U, q y ≠ 0 → Horizontal (fun w ↦ (F w).fil) y) :
    ∃ G : E → Flag M, (∀ y, q y ≠ 0 → G y = F y) ∧
      ∀ y ∈ U, Horizontal (fun w ↦ (G w).fil) y := by
  classical
  obtain ⟨w,hw⟩ : ∃ w, q w ≠ 0 := by
    by_contra! h
    exact hq (ContinuousLinearMap.ext h)
  let v : E := (q w)⁻¹ • w
  have hv : q v = 1 := by simp [v,hw]
  let : Nonempty (Flag M) := ⟨F 0⟩
  let G (y : E) := if q y = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun t ↦ F (y + t • v)) else F y
  have he (y : E) (hy : q y ≠ 0) : G y = F y := ite_eq_right hy
  have hh (y : E) (hy : y ∈ U) (hn : q y ≠ 0) : Horizontal (fun w ↦ (G w).fil) y := by
    apply (hf _ hy hn).congr
    filter_upwards [q.continuous.continuousAt.eventually_ne hn] with z hz
    rw [he z hz]
  refine ⟨G,he,fun y hy ↦ horizontal_across_kernel hq ho ?_ hh hy⟩
  apply continuous_across_kernel ho hh hv
  intro z hz hz0
  obtain ⟨B,hB⟩ := normal_limit ho hf hv hz hz0
  rw [show G z = B by simp only [G,ite_eq_left hz0,hB.limUnder_eq]]
  apply hB.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (he _ (by simpa [hz0,hv] using (show t ≠ 0 from ht))).symm

variable {ι : Type} {l : ι → E →L[ℂ] ℂ}

omit [FiniteDimensional ℂ E] in
private theorem hyperplane_complement (s : Finset ι) (hl : ∀ i ∈ s, l i ≠ 0) :
    IsOpen {y | ∀ i ∈ s, l i y ≠ 0} ∧ Dense {y | ∀ i ∈ s, l i y ≠ 0} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    obtain ⟨ho,hd⟩ := ih (fun j hj ↦ hl j (Finset.mem_insert_of_mem hj))
    rw [show {y | ∀ j ∈ insert i s, l j y ≠ 0} = {y | l i y ≠ 0} ∩ {y | ∀ j ∈ s, l j y ≠ 0}
      by ext; simp]
    exact ⟨(isOpen_ne_fun (l i).continuous continuous_const).inter ho,
      (off_kernel_dense (hl i (Finset.mem_insert_self i s))).inter_of_isOpen_right hd ho⟩

/-- Simultaneous extension across any finite family of nonzero linear forms.
No linear independence is required, and uniqueness is on the original open,
not just along the individual transverse germs. -/
theorem extend_hyperplanes (s : Finset ι) (hl : ∀ i ∈ s, l i ≠ 0) (ho : IsOpen U)
    (hf : ∀ y ∈ U, (∀ i ∈ s, l i y ≠ 0) → Horizontal (fun w ↦ (F w).fil) y) :
    ∃ G : E → Flag M, (∀ y ∈ U, (∀ i ∈ s, l i y ≠ 0) → G y = F y) ∧
      (∀ y ∈ U, Horizontal (fun w ↦ (G w).fil) y) ∧
      ∀ D : E → Flag M, ContinuousOn D U → (∀ y ∈ U, (∀ i ∈ s, l i y ≠ 0) → D y = F y) →
        Set.EqOn D G U := by
  classical
  suffices ∃ G : E → Flag M, (∀ y ∈ U, (∀ i ∈ s, l i y ≠ 0) → G y = F y) ∧
      ∀ y ∈ U, Horizontal (fun w ↦ (G w).fil) y by
    obtain ⟨G,he,hh⟩ := this
    refine ⟨G,he,hh,fun D hc hd y hy ↦ ?_⟩
    have : (𝓝[{z | ∀ i ∈ s, l i z ≠ 0}] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((hyperplane_complement s hl).2 y)
    have eq : D =ᶠ[𝓝[{z | ∀ i ∈ s, l i z ≠ 0}] y] G := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with z hz hu
      exact (hd z hu hz).trans (he z hu hz).symm
    exact tendsto_nhds_unique ((ho.continuousOn_iff.mp hc hy).tendsto.mono_left nhdsWithin_le_nhds)
      (((hh _ hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eq.symm)
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F,fun _ _ _ ↦ rfl,fun y hy ↦ hf y hy (by simp)⟩
  | @insert i s _ ih =>
    have hls (j) (hj : j ∈ s) := hl j (Finset.mem_insert_of_mem hj)
    have ho' := ho.inter (hyperplane_complement s hls).1
    obtain ⟨G,he,hh⟩ := extend_kernel (F := F) (hl i (Finset.mem_insert_self i s)) ho'
      (fun y hy hn ↦ hf y hy.1 (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hn
        · exact hy.2 j hj))
    obtain ⟨D,hd,hD⟩ := ih hls (F := G) (fun y hy hm ↦ hh y ⟨hy,hm⟩)
    refine ⟨D,fun y hy hm ↦ ?_,hD⟩
    exact (hd y hy (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))).trans
      (he y (hm i (Finset.mem_insert_self i s)))

end Crossing
end Higgs.Plucker

/-! ### Actual markings on punctured products

Pass from the topology of the product of punctured discs to the open subset
of complex affine space. Only the flags extend across the coordinate planes.
-/
namespace PolyDisc
variable {n : ℕ} {ρ s : ℝ}

def interiorBox (n : ℕ) (ρ : ℝ) : Set (Cn n) := {z | ∀ i, ‖z i‖ < ρ}

def puncturedBox (n : ℕ) (ρ : ℝ) : Set (Cn n) := {z | ∀ i, z i ∈ punctured ρ}

def unmark (t : Fin n → punctured ρ) : Cn n := fun i ↦ (t i).val

theorem unmark_mem (t : Fin n → punctured ρ) : unmark t ∈ puncturedBox n ρ :=
  fun i ↦ (t i).property

theorem continuous_unmark : Continuous (unmark (n := n) (ρ := ρ)) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

theorem open_interiorBox : IsOpen (interiorBox n ρ) := by
  simp only [interiorBox,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i).norm continuous_const

theorem open_puncturedBox : IsOpen (puncturedBox n ρ) := by
  have ho : IsOpen (punctured ρ) := isClosed_singleton.isOpen_compl.inter
    (isOpen_lt continuous_norm continuous_const)
  simp only [puncturedBox,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ ho.preimage (continuous_apply i)

/-- The continuous map used by the actual fundamental group representation. -/
def onProduct {X : Type} [TopologicalSpace X] {φ : Cn n → X}
    (hc : ContinuousOn φ (puncturedBox n ρ)) : C((Fin n → punctured ρ),X) :=
  ⟨_,hc.comp_continuous continuous_unmark unmark_mem⟩

/-- A based lift needs the coordinate loops to fix only the specified point.
The ordered word argument uses the stabilizer, not commutativity of permutations. -/
theorem based_lift_iff_axes {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {v : Y → X} (hv : IsCoveringMap v) (hs : 0 < s) (hsρ : s < ρ)
    (d : C((Fin n → punctured ρ),X)) (u : v ⁻¹' {d (PolyDisc.base n hs hsρ)}) :
    (∃ σ : C((Fin n → punctured ρ),Y), σ (PolyDisc.base n hs hsρ) = u.val ∧ ∀ t, v (σ t) = d t) ↔
      ∀ i, hv.monodromy (FundamentalGroup.map d (PolyDisc.base n hs hsρ)
        (axisClass hs hsρ i)).toPath u = u := by
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
  let : LocallyPathConnectedSpace (punctured ρ) := Disc.locallyPathConnected ρ
  rw [← fixed_iff_based_lift (t := PolyDisc.base n hs hsρ) hv d u]
  refine ⟨fun h i ↦ h (axisClass hs hsρ i),fun h γ ↦ ?_⟩
  let o := PolyDisc.base n hs hsρ
  let τ := (hv.monodromyPerm (d o)).comp (FundamentalGroup.map d o)
  let K := MulAction.stabilizer (Equiv.Perm (v ⁻¹' {d o})) u
  change τ γ ∈ K
  obtain ⟨a,ha⟩ := exists_zword hs hsρ γ
  rw [ha,map_zword]
  apply K.list_prod_mem
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact K.zpow_mem (show τ (axisClass hs hsρ i) ∈ K from h i) _

private theorem to_plot {Y : Type} [TopologicalSpace Y] (σ : C((Fin n → punctured ρ),Y))
    (y : Y) : ∃ f : Cn n → Y, ContinuousOn f (puncturedBox n ρ) ∧ ∀ t, f (unmark t) = σ t := by
  classical
  let f : Cn n → Y := Function.extend unmark σ (fun _ ↦ y)
  have hi : Function.Injective (unmark (n := n) (ρ := ρ)) :=
    fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have he (t) : f (unmark t) = σ t := hi.extend_apply _ _ _
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,he⟩
  let j : puncturedBox n ρ → Fin n → punctured ρ := fun z i ↦ ⟨z.val i,z.property i⟩
  have hj : Continuous j := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk (fun z : puncturedBox n ρ ↦ z.property i)
  rw [show (puncturedBox n ρ).domRestrict f = σ ∘ j from funext fun z ↦ he (j z)]
  exact σ.continuous.comp hj

theorem extend_box {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {M : Model B} {q : Cn n → Flag M}
    (hh : ∀ t ∈ puncturedBox n ρ, Horizontal (fun w ↦ (q w).fil) t) :
    ∃ Q : Cn n → Flag M, (∀ t, Q (unmark t) = q (unmark (ρ := ρ) t)) ∧
      (∀ t ∈ interiorBox n ρ, Horizontal (fun w ↦ (Q w).fil) t) ∧
      ∀ D : Cn n → Flag M, ContinuousOn D (interiorBox n ρ) →
        (∀ t, D (unmark t) = q (unmark (ρ := ρ) t)) → Set.EqOn D Q (interiorBox n ρ) := by
  let l : Fin n → Cn n →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  have hl (i) (_ : i ∈ Finset.univ) : l i ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun g : Cn n →L[ℂ] ℂ ↦ g (fun _ ↦ 1)) h : (1 : ℂ) = 0)
  obtain ⟨Q,he,hQ,hu⟩ := Higgs.Plucker.extend_hyperplanes (F := q) Finset.univ hl
    (open_interiorBox (n := n) (ρ := ρ))
    (fun z hz hn ↦ hh z (fun i ↦ ⟨hn i (Finset.mem_univ _),hz i⟩))
  refine ⟨Q,fun t ↦ he _ (fun i ↦ (t i).property.2) (fun i _ ↦ (t i).property.1),hQ,?_⟩
  exact fun D hc hd ↦ hu D hc fun z hz hn ↦ hd (fun i ↦ ⟨z i,hn i (Finset.mem_univ _),hz i⟩)

end PolyDisc

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
variable {n : ℕ} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}

/-- A based marking lives on the product of punctured discs. The extended
flag takes values in the single polarized model of the starting frame. -/
structure MarkedProduct (φ : Cn n → P.O.ratPt) (hs : 0 < s) (hsρ : s < ρ) (y : r.V) where
  frame : C((Fin n → punctured ρ),r.V)
  based : frame (PolyDisc.base n hs hsρ) = y
  covers : ∀ t, r.v (frame t) = φ (unmark t)
  flag : Cn n → Flag (r.markedModel h a y)
  filtration : ∀ t, (flag (unmark t)).fil = r.markedFil h a (frame t)
  horizontal : ∀ t ∈ interiorBox n ρ, Horizontal (fun w ↦ (flag w).fil) t

/-- All analytic input is derived from holomorphy downstairs and a continuous
marking upstairs. No lift is required over the missing coordinate planes. -/
theorem markedProduct_of_lift (hp : HolOn φ (puncturedBox n ρ)) (hs : 0 < s) (hsρ : s < ρ)
    {y : r.V} (σ : C((Fin n → punctured ρ),r.V)) (hb : σ (PolyDisc.base n hs hsρ) = y)
    (he : ∀ t, r.v (σ t) = φ (unmark t)) : Nonempty (r.MarkedProduct h a φ hs hsρ y) := by
  classical
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
  obtain ⟨f,hc,ef⟩ := PolyDisc.to_plot σ y
  have hy (t : Fin n → punctured ρ) : r.markedPairing b y = r.markedPairing b (σ t) := by
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous σ.continuous).apply_eq_of_preconnectedSpace
      (PolyDisc.base n hs hsρ) t
  have hf (z) (hz : z ∈ puncturedBox n ρ) : r.markedPairing b y = r.markedPairing b (f z) := by
    let t : Fin n → punctured ρ := fun i ↦ ⟨z i,hz i⟩
    exact (hy t).trans (congrArg (r.markedPairing b) (ef t).symm)
  let q : Cn n → Flag (r.markedModel h a y) := fun z ↦
    if hz : z ∈ puncturedBox n ρ then ⟨_,r.marked_positive h a (hf z hz)⟩
    else ⟨_,r.marked_positive h a rfl⟩
  have eq (z) (hz : z ∈ puncturedBox n ρ) : (q z).fil = r.markedFil h a (f z) := by
    simp only [q,dite_eq_left hz]
  have hh (z) (hz : z ∈ puncturedBox n ρ) : Horizontal (fun w ↦ (q w).fil) z := by
    have hd : HolAt (r.v ∘ f) z := by
      apply (hp hz).congr
      filter_upwards [open_puncturedBox.eventually_mem hz] with w hw
      let t : Fin n → punctured ρ := fun i ↦ ⟨w i,hw i⟩
      exact ((congrArg r.v (ef t)).trans (he t)).symm
    exact (r.marked_horizontal_plot h a (open_puncturedBox.continuousOn_iff.mp hc hz) hd).congr
      ((open_puncturedBox.eventually_mem hz).mono fun w hw ↦ (eq w hw).symm)
  obtain ⟨Q,hQ,hH,_⟩ := extend_box (q := q) hh
  refine ⟨σ,hb,he,Q,fun t ↦ ?_,hH⟩
  rw [hQ t,eq _ (unmark_mem t),ef]

/-- A test for the specified initial marking, not for a quotient flag with
possibly nontrivial stabilizer. -/
theorem markedProduct_iff_axes (hp : HolOn φ (puncturedBox n ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (u : r.v ⁻¹' {onProduct hp.continuousOn (PolyDisc.base n hs hsρ)}) :
    Nonempty (r.MarkedProduct h a φ hs hsρ u.val) ↔
      ∀ i, r.hv.monodromy (FundamentalGroup.map (onProduct hp.continuousOn) (PolyDisc.base n hs hsρ)
        (axisClass hs hsρ i)).toPath u = u := by
  rw [← based_lift_iff_axes r.hv hs hsρ (onProduct hp.continuousOn) u]
  exact ⟨fun ⟨E⟩ ↦ ⟨E.frame,E.based,E.covers⟩,
    fun ⟨σ,hb,he⟩ ↦ r.markedProduct_of_lift h a hp hs hsρ σ hb he⟩

/-- Requiring a marked extension for every initial frame is equivalent to
triviality on the coordinate loops in the selected transport representation. -/
theorem markedProduct_iff_monodromy (hp : HolOn φ (puncturedBox n ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (p : Path r.o (onProduct hp.continuousOn (PolyDisc.base n hs hsρ))) :
    (∀ u : r.v ⁻¹' {onProduct hp.continuousOn (PolyDisc.base n hs hsρ)},
      Nonempty (r.MarkedProduct h a φ hs hsρ u.val)) ↔
      ∀ i, restrictRep r.monodromy (onProduct hp.continuousOn) (a := PolyDisc.base n hs hsρ) p
        (axisClass hs hsρ i) = 1 := by
  simp only [r.markedProduct_iff_axes h a hp hs hsρ]
  rw [forall_comm]
  refine forall_congr' fun i ↦ ?_
  let γ := FundamentalGroup.map (onProduct hp.continuousOn) (PolyDisc.base n hs hsρ)
    (axisClass hs hsρ i)
  exact ((r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains r.x _).trans (Window.monodromy_change r.hv p γ)).symm

namespace MarkedProduct
variable {r h a} {hs : 0 < s} {hsρ : s < ρ} {y : r.V} (E : r.MarkedProduct h a φ hs hsρ y)

theorem hol {t : Cn n} (ht : t ∈ interiorBox n ρ) : HolAt E.flag t := by
  apply flag_horizontal_hol
  exact (open_interiorBox.eventually_mem ht).mono E.horizontal

/-- Uniqueness is simultaneous across all strata of the coordinate divisor,
including their intersections, and only for the same initial marking. -/
theorem flag_unique (D : r.MarkedProduct h a φ hs hsρ y) :
    Set.EqOn E.flag D.flag (interiorBox n ρ) := by
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected (hs.trans hsρ)
  have ef := r.hv.eq_of_comp_eq E.frame.continuous D.frame.continuous
    (funext fun t ↦ (E.covers t).trans (D.covers t).symm)
    (PolyDisc.base n hs hsρ) (E.based.trans D.based.symm)
  have he (t : Fin n → punctured ρ) : D.flag (unmark t) = E.flag (unmark t) := by
    have eq : (D.flag (unmark t)).fil = (E.flag (unmark t)).fil := by
      rw [D.filtration,E.filtration,congrFun ef t]
    generalize D.flag (unmark t) = v, E.flag (unmark t) = w at eq ⊢
    cases v; cases w; congr
  obtain ⟨Q,_,_,hu⟩ := extend_box (q := E.flag) (ρ := ρ)
    (fun z hz ↦ E.horizontal z (fun i ↦ (hz i).2))
  exact (hu E.flag (fun _ ht ↦ (E.hol ht).continuousAt.continuousWithinAt) (fun _ ↦ rfl)).trans
    (hu D.flag (fun _ ht ↦ (D.hol ht).continuousAt.continuousWithinAt) he).symm

/-- The normalization varies holomorphically through a crossing, with the
entries and all determinant ratios computed from bases of the extended steps. -/
theorem exists_pivot {x : Cn n} (hx : x ∈ interiorBox n ρ) {m : ℕ} (d : Basis (Fin m) ℂ B) :
    ∃ k, ∀ᶠ t in 𝓝 x, LocalPivot E.flag x d k t :=
  exists_localPivot ((open_interiorBox.eventually_mem hx).mono fun _ ht ↦ E.hol ht) d

end MarkedProduct

/-- The coordinate-loop test alone supplies the marking for each prescribed
frame. The normed model and the ambient basis are fixed by the selected data;
no lift, limit flag, nonvanishing minor or evaluation identity is an input. -/
theorem exists_axes_plucker (hp : HolOn φ (puncturedBox n ρ)) (hs : 0 < s) (hsρ : s < ρ)
    (p : Path r.o (onProduct hp.continuousOn (PolyDisc.base n hs hsρ)))
    (hm : ∀ i, restrictRep r.monodromy (onProduct hp.continuousOn) (a := PolyDisc.base n hs hsρ) p
      (axisClass hs hsρ i) = 1)
    (u : r.v ⁻¹' {onProduct hp.continuousOn (PolyDisc.base n hs hsρ)}) :
    let a₀ := identify F.i₀ F.C b r.b
    let d := finBasis ℂ (chartSpace G b F.A F.q F.i₀)
    ∃ E : r.MarkedProduct h a₀ φ hs hsρ u.val,
      (∀ D : r.MarkedProduct h a₀ φ hs hsρ u.val, Set.EqOn E.flag D.flag (interiorBox n ρ)) ∧
      ∀ x ∈ interiorBox n ρ, ∃ k, ∀ᶠ t in 𝓝 x, LocalPivot E.flag x d k t := by
  obtain ⟨E⟩ := (r.markedProduct_iff_monodromy h (identify F.i₀ F.C b r.b) hp hs hsρ p).mpr hm u
  exact ⟨E,E.flag_unique,fun _ hx ↦ E.exists_pivot hx (finBasis ℂ _)⟩

end SelectedFrame.Restriction

/-! ### Local frames at a mixed crossing of a resolved sheet

A normal slice is constructed from the active equations, not supplied with a
holomorphic lift. Near a point of the partially filled box we lift a small
ball to the extended *covering* and read its marking back only on the open
complement. This works even if the other axes have nontrivial monodromy.
-/
namespace PolyDisc
open Metric LocalFrames
set_option maxHeartbeats 5000000
variable {n : ℕ} {ρ : ℝ} {I : Set (Fin n)}

/-- The SNC chart supplies both the downstairs holomorphic disc and the actual
lift to the complement on its punctured part. The torus test is valid at all
smaller radii. No regularity of a chosen continuous normal germ is assumed. -/
theorem exists_normal_plot {Z A : SchFT ℂ} (j : A ⟶ Z) [IsOpenImmersion j.hom]
    {ι : Type} {D : ι → Z.X.IdealSheafData} {y : Z.ratPt}
    (hs : Z.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (ψ : Cn n → Z.ratPt) (φ : Cn n → A.ratPt)
        (hp : HolOn φ (puncturedBox n ρ)),
      ψ 0 = y ∧ HolOn ψ (interiorBox n ρ) ∧ Set.InjOn ψ (interiorBox n ρ) ∧
      Set.EqOn (j.pt ∘ φ) ψ (puncturedBox n ρ) ∧
      ∀ {s : ℝ} (hs : 0 < s) (hsρ : s < ρ),
        IsNormalTorus j D y (fun i ↦ (a i).val) (radiusTorus (onProduct hp.continuousOn) hs hsρ) := by
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  obtain ⟨u,hu,hl,_,_⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let f (z : Cn n) := (z,(e y).2)
  have hf (z : Cn n) : HolAt f z := regAt_id.prodMk regAt_const
  have htgt (z) (h : z ∈ interiorBox n t) : f z ∈ e.target := by
    apply hsub
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,by simpa [f] using ht⟩
    rw [hz,dist_zero_right]
    exact (pi_norm_lt_iff ht).mpr h
  have hin (z) (h : z ∈ puncturedBox n t) : f z ∈ Arc.normalLocus e :=
    ⟨htgt z (fun i ↦ (h i).2),fun i ↦ (h i).1⟩
  let φ := u ∘ f
  have hc : ContinuousOn φ (puncturedBox n t) :=
    hu.comp (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z h ↦ hin z h)
  have hp : HolOn φ (puncturedBox n t) := by
    intro z h
    obtain ⟨c,hc',he',_⟩ := (j.holIsoAt_pt (φ z)).exists_chart_subset Filter.univ_mem
    have ht' : e.symm (f z) ∈ c.target := by
      rw [← hl _ (hin z h),← he']
      exact c.map_source hc'
    apply (((c.symm_regAt ht').comp (e.symm_regAt (hin z h).1)).comp (hf z)).congr
    filter_upwards [open_puncturedBox.eventually_mem h,
      (open_puncturedBox.continuousOn_iff.mp hc h).eventually (c.open_source.eventually_mem hc')]
      with v hv hv'
    change c.symm (e.symm (f v)) = φ v
    rw [← hl _ (hin v hv),← he']
    exact c.left_inv hv'
  refine ⟨t,ht,e.symm ∘ f,φ,hp,?_,fun z h ↦ (e.symm_regAt (htgt z h)).comp (hf z),?_,
    fun z h ↦ hl _ (hin z h),?_⟩
  · rw [Function.comp_apply,show f 0 = e y from Prod.ext hz.symm rfl,e.left_inv hx]
  · intro z h v h' eq
    have eg : e (e.symm (f z)) = e (e.symm (f v)) := congrArg e eq
    rw [e.right_inv (htgt z h),e.right_inv (htgt v h')] at eg
    exact congrArg Prod.fst eg
  · intro s hs' hsρ
    let χ : ℂ × (Fin n → ℂ) → A.ratPt := φ ∘ Prod.snd
    have hχ : ContinuousOn χ (domain n t) := hc.comp continuous_snd.continuousOn (fun _ h ↦ h.2)
    obtain ⟨g⟩ := normalGerm_of_inverse (j := j) (D := D) (l := fun i ↦ (a i).val)
      (χ := χ) w e hx hz hw heq ht (fun p h ↦ hl _ (hin p h.2))
    exact radiusTorus_normal hχ g hs' hsρ

/-- An open presentation of the partial product in the ambient complex space. -/
def partialBox (I : Set (Fin n)) (ρ : ℝ) : Set (Cn n) := {z | ∀ i, z i ∈ discAt I ρ i}

/-- Shrink away from all axes not passing through `x`. The punctured part of
this ball is a product of balls and centred punctured discs, also for `n = 0`. -/
theorem clean_ball {x : Cn n} (hx : x ∈ partialBox I ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ partialBox I ρ ∧
      (ball x ε ∩ puncturedBox n ρ).Nonempty ∧
      IsPreconnected (ball x ε ∩ puncturedBox n ρ) := by
  classical
  have he : ∀ᶠ z in 𝓝 x, ∀ i, ‖z i‖ < ρ ∧ (x i ≠ 0 → z i ≠ 0) := by
    refine eventually_all.mpr fun i ↦ ?_
    have ht : ContinuousAt (fun z : Cn n ↦ z i) x := (continuous_apply i).continuousAt
    refine (ht.norm.eventually (gt_mem_nhds (hx i).1)).and ?_
    by_cases h : x i = 0
    · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
    · exact (ht.eventually_ne h).mono fun _ hz _ ↦ hz
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp he
  have hinc : ball x ε ⊆ partialBox I ρ := fun _ hz i ↦
    ⟨(hsub hz i).1,fun hi ↦ (hsub hz i).2 ((hx i).2 hi)⟩
  let D (i : Fin n) := if x i = 0 then punctured ε else ball (x i) ε
  have eq : ball x ε ∩ puncturedBox n ρ = Set.univ.pi D := by
    ext z
    have hb : z ∈ ball x ε ↔ ∀ i, z i ∈ ball (x i) ε := by
      simp only [mem_ball,dist_eq_norm,pi_norm_lt_iff hε,Pi.sub_apply]
    constructor
    · intro hz i _
      by_cases h : x i = 0
      · exact (show D i = punctured ε by simp [D,h]).symm ▸
          (show z i ∈ punctured ε from ⟨(hz.2 i).1,by simpa [h] using (hb.mp hz.1 i)⟩)
      · simpa [D,h] using hb.mp hz.1 i
    · intro hz
      have hm : z ∈ ball x ε := hb.mpr fun i ↦ by
        have hi := hz i (Set.mem_univ i)
        by_cases h : x i = 0
        · simp only [D,h,ite_true] at hi
          simpa [h] using hi.2
        · simpa [D,h] using hi
      refine ⟨hm,fun i ↦ ⟨?_,(hsub hm i).1⟩⟩
      by_cases h : x i = 0
      · have hi := hz i (Set.mem_univ i)
        simp only [D,h,ite_true] at hi
        exact hi.1
      · exact (hsub hm i).2 h
  have hD (i) : (D i).Nonempty ∧ IsPreconnected (D i) := by
    unfold D
    split
    · let : PathConnectedSpace (punctured ε) := Disc.pathConnected hε
      exact ⟨Set.nonempty_coe_sort.mp inferInstance,
        isPreconnected_iff_preconnectedSpace.mpr inferInstance⟩
    · exact ⟨⟨_,mem_ball_self hε⟩,(convex_ball _ _).isPreconnected⟩
  refine ⟨ε,hε,hinc,?_⟩
  rw [eq]
  choose z hz using fun i ↦ (hD i).1
  exact ⟨⟨z,fun i _ ↦ hz i⟩,isPreconnected_univ_pi fun i ↦ (hD i).2⟩

/-- Use a covering over the partly filled product to recover a marking on the
punctured part of any ball in it, through *any* prescribed original fibre point.
The homeomorphism of pullbacks is only used on the punctured part. -/
theorem lift_ball {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {v : V → X}
    {φ : Cn n → X} {hc : ContinuousOn φ (puncturedBox n ρ)}
    (he : ExtendsAlong v (onProduct hc) (inclusion I ρ))
    {x : Cn n} {ε : ℝ} (hi : ball x ε ⊆ partialBox I ρ)
    {z : Cn n} (hz : z ∈ ball x ε ∩ puncturedBox n ρ) {y : V} (hy : v y = φ z) :
    ∃ σ : Cn n → V, ContinuousOn σ (ball x ε ∩ puncturedBox n ρ) ∧ σ z = y ∧
      Set.EqOn (v ∘ σ) φ (ball x ε ∩ puncturedBox n ρ) := by
  classical
  obtain ⟨W,tW,w,hw,Φ,hΦ⟩ := he
  let U := ball x ε ∩ puncturedBox n ρ
  let ι : U → ball x ε := fun u ↦ ⟨u.val,u.property.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let t : U → Fin n → punctured ρ := fun u i ↦ ⟨u.val i,u.property.2 i⟩
  have ht : Continuous t := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  let g : C(↥(ball x ε),PartialDisc I ρ) :=
    ⟨fun u i ↦ ⟨u.val i,hi u.property i⟩,continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩
  let u₀ : U := ⟨z,hz⟩
  let y₀ : Total v (onProduct hc) := ⟨(t u₀,y),hy⟩
  have hb : w (Φ y₀).val.2 = g (ι u₀) := (Φ y₀).property.trans (congrArg (inclusion I ρ) (hΦ y₀))
  let : ContractibleSpace (ball x ε) := (convex_ball x ε).contractibleSpace ⟨z,hz.1⟩
  let : LocallyPathConnectedSpace (ball x ε) := (convex_ball x ε).locallyPathConnectedSpace
  obtain ⟨ℓ,⟨hℓ₀,hℓ⟩,_⟩ := hw.existsUnique_continuousMap_lifts g (ι u₀) _ hb
  let m : C(↥U,Total w (inclusion I ρ)) :=
    ⟨fun u ↦ ⟨(t u,ℓ (ι u)),congrFun hℓ (ι u)⟩,
      (ht.prodMk (ℓ.continuous.comp hι)).subtype_mk _⟩
  have hm : m u₀ = Φ y₀ := Subtype.ext (Prod.ext (hΦ y₀).symm hℓ₀)
  let f (u : U) := (Φ.symm (m u)).val.2
  have hf : Continuous f := (continuous_subtype_val.comp (Φ.symm.continuous.comp m.continuous)).snd
  let σ : Cn n → V := Function.extend (Subtype.val : U → Cn n) f (fun _ ↦ y)
  have eσ (u : U) : σ u.val = f u := Subtype.val_injective.extend_apply _ _ _
  refine ⟨σ,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩
  · rw [show U.domRestrict σ = f from funext eσ]
    exact hf
  · change σ u₀.val = y
    rw [eσ]
    simp only [f,hm,Homeomorph.symm_apply_apply,y₀]
  · intro b hb
    let u : U := ⟨b,hb⟩
    have em : (Φ.symm (m u)).val.1 = t u := by
      have e := (hΦ (Φ.symm (m u))).symm
      rw [Homeomorph.apply_symm_apply] at e
      exact e
    change v (σ u.val) = φ u.val
    rw [eσ]
    exact (Φ.symm (m u)).property.trans (congrArg (onProduct hc) em)

/-- Removable singularities on any open subdomain of the box. Retain the
relative domain in uniqueness so that overlapping branches can be compared. -/
theorem extend_subbox {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {M : Model B} {q : Cn n → Flag M} {U : Set (Cn n)}
    (ho : IsOpen U) (hi : U ⊆ interiorBox n ρ)
    (hh : ∀ t ∈ U ∩ puncturedBox n ρ, Horizontal (fun w ↦ (q w).fil) t) :
    ∃ Q : Cn n → Flag M, Set.EqOn Q q (U ∩ puncturedBox n ρ) ∧
      (∀ t ∈ U, Horizontal (fun w ↦ (Q w).fil) t) ∧
      ∀ D : Cn n → Flag M, ContinuousOn D U → Set.EqOn D q (U ∩ puncturedBox n ρ) →
        Set.EqOn D Q U := by
  let l : Fin n → Cn n →L[ℂ] ℂ := fun i ↦ ContinuousLinearMap.proj i
  have hl (i) (_ : i ∈ Finset.univ) : l i ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun g : Cn n →L[ℂ] ℂ ↦ g (fun _ ↦ 1)) h : (1 : ℂ) = 0)
  obtain ⟨Q,he,hQ,hu⟩ := Higgs.Plucker.extend_hyperplanes (F := q) Finset.univ hl ho
    (fun z hz hn ↦ hh z ⟨hz,fun i ↦ ⟨hn i (Finset.mem_univ _),hi hz i⟩⟩)
  refine ⟨Q,fun _ hz ↦ he _ hz.1 (fun i _ ↦ (hz.2 i).1),hQ,?_⟩
  exact fun D hc hd ↦ hu D hc fun _ hz hn ↦ hd ⟨hz,fun i ↦ ⟨hn i (Finset.mem_univ _),hi hz i⟩⟩

end PolyDisc

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
variable {n : ℕ} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}

open Metric LocalFrames
variable {ε : ℝ} {I : Set (Fin n)} {x z : Cn n} {y : r.V}

/-- A local branch over a *ball* in the partly filled box, through a specified
marking at a punctured point `z`. Only the flag lives on the entire ball. -/
structure MarkedBall (φ : Cn n → P.O.ratPt) (ρ : ℝ) (x : Cn n) (ε : ℝ) (z : Cn n) (y : r.V) where
  frame : Cn n → r.V
  cont : ContinuousOn frame (ball x ε ∩ puncturedBox n ρ)
  based : frame z = y
  covers : Set.EqOn (r.v ∘ frame) φ (ball x ε ∩ puncturedBox n ρ)
  flag : Cn n → Flag (r.markedModel h a y)
  filtration : ∀ t ∈ ball x ε ∩ puncturedBox n ρ, (flag t).fil = r.markedFil h a (frame t)
  horizontal : ∀ t ∈ ball x ε, Horizontal (fun w ↦ (flag w).fil) t

/-- Construct a single polarized model on the punctured ball by flatness, then
extend its horizontal flag jointly over all the axes meeting the ball. -/
theorem markedBall_of_extension (hp : HolOn φ (puncturedBox n ρ))
    (he : ExtendsAlong r.v (onProduct hp.continuousOn) (inclusion I ρ))
    (hi : ball x ε ⊆ partialBox I ρ) (hc : IsPreconnected (ball x ε ∩ puncturedBox n ρ))
    (hz : z ∈ ball x ε ∩ puncturedBox n ρ) (hy : r.v y = φ z) :
    Nonempty (r.MarkedBall h a φ ρ x ε z y) := by
  classical
  obtain ⟨σ,hσ,hb,hm⟩ := lift_ball he hi hz hy
  let U := ball x ε ∩ puncturedBox n ρ
  have ho : IsOpen U := isOpen_ball.inter open_puncturedBox
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have hf (t) (ht : t ∈ U) : r.markedPairing b y = r.markedPairing b (σ t) := by
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp hσ)).apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨t,ht⟩
  let q : Cn n → Flag (r.markedModel h a y) := fun t ↦
    if ht : t ∈ U then ⟨_,r.marked_positive h a (hf t ht)⟩ else ⟨_,r.marked_positive h a rfl⟩
  have eq (t) (ht : t ∈ U) : (q t).fil = r.markedFil h a (σ t) := by
    simp only [q,dite_eq_left ht]
  have hh (t) (ht : t ∈ U) : Horizontal (fun w ↦ (q w).fil) t := by
    have hd : HolAt (r.v ∘ σ) t :=
      (hp ht.2).congr ((ho.eventually_mem ht).mono fun _ hw ↦ (hm hw).symm)
    exact (r.marked_horizontal_plot h a (ho.continuousOn_iff.mp hσ ht) hd).congr
      ((ho.eventually_mem ht).mono fun w hw ↦ (eq w hw).symm)
  obtain ⟨Q,hQ,hH,_⟩ := extend_subbox (q := q) (ρ := ρ) (U := ball x ε) isOpen_ball
    (fun _ ht i ↦ (hi ht i).1) hh
  exact ⟨σ,hσ,hb,hm,Q,fun t ht ↦ (congrArg Flag.fil (hQ ht)).trans (eq t ht),hH⟩

namespace MarkedBall
variable {r h a} (E : r.MarkedBall h a φ ρ x ε z y)

theorem hol {t : Cn n} (ht : t ∈ ball x ε) : HolAt E.flag t :=
  flag_horizontal_hol ((isOpen_ball.eventually_mem ht).mono E.horizontal)

/-- The flag is independent of the auxiliary covering extension. -/
theorem flag_unique (hi : ball x ε ⊆ interiorBox n ρ)
    (hc : IsPreconnected (ball x ε ∩ puncturedBox n ρ)) (hz : z ∈ ball x ε ∩ puncturedBox n ρ)
    (D : r.MarkedBall h a φ ρ x ε z y) : Set.EqOn E.flag D.flag (ball x ε) := by
  let U := ball x ε ∩ puncturedBox n ρ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have ef : U.domRestrict E.frame = U.domRestrict D.frame := r.hv.eq_of_comp_eq
    (continuousOn_iff_continuous_domRestrict.mp E.cont)
    (continuousOn_iff_continuous_domRestrict.mp D.cont)
    (funext fun t ↦ (E.covers t.property).trans (D.covers t.property).symm)
    ⟨z,hz⟩ (E.based.trans D.based.symm)
  have he : Set.EqOn D.flag E.flag U := by
    intro t ht
    have eq : (D.flag t).fil = (E.flag t).fil := by
      rw [D.filtration _ ht,E.filtration _ ht,show E.frame t = D.frame t from congrFun ef ⟨t,ht⟩]
    generalize D.flag t = v, E.flag t = w at eq ⊢
    cases v; cases w; congr
  obtain ⟨Q,_,_,hu⟩ := extend_subbox (q := E.flag) isOpen_ball hi
    (fun t ht ↦ E.horizontal t ht.1)
  exact (hu E.flag (fun _ ht ↦ (E.hol ht).continuousAt.continuousWithinAt) (fun _ _ ↦ rfl)).trans
    (hu D.flag (fun _ ht ↦ (D.hol ht).continuousAt.continuousWithinAt) he).symm

theorem exists_pivot {t : Cn n} (ht : t ∈ ball x ε) {m : ℕ} (d : Basis (Fin m) ℂ B) :
    ∃ k, ∀ᶠ w in 𝓝 t, LocalPivot E.flag t d k w :=
  exists_localPivot ((isOpen_ball.eventually_mem ht).mono fun _ hw ↦ E.hol hw) d

end MarkedBall

/-- The neighbourhood is uniform in the initial marking. The punctured fibre
is inhabited, and in each marking every point of the neighbourhood has a
common nonzero Plücker pivot for all jumps. -/
def HasBallPlucker (φ : Cn n → P.O.ratPt) (I : Set (Fin n)) (ρ : ℝ) (x : Cn n) : Prop :=
  let a₀ := identify F.i₀ F.C b r.b
  let d := finBasis ℂ (chartSpace G b F.A F.q F.i₀)
  ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ partialBox I ρ ∧
    (∃ z ∈ ball x ε ∩ puncturedBox n ρ, ∃ y, r.v y = φ z) ∧
    ∀ z ∈ ball x ε ∩ puncturedBox n ρ, ∀ y, r.v y = φ z →
      ∃ E : r.MarkedBall h a₀ φ ρ x ε z y,
        (∀ D : r.MarkedBall h a₀ φ ρ x ε z y, Set.EqOn E.flag D.flag (ball x ε)) ∧
        ∀ t ∈ ball x ε, ∃ k, ∀ᶠ w in 𝓝 t, LocalPivot E.flag t d k w

theorem hasBallPlucker_of_extension (hp : HolOn φ (puncturedBox n ρ))
    (he : ExtendsAlong r.v (onProduct hp.continuousOn) (inclusion I ρ)) (hx : x ∈ partialBox I ρ) :
    r.HasBallPlucker h φ I ρ x := by
  obtain ⟨ε,hε,hi,⟨z,hz⟩,hc⟩ := clean_ball hx
  obtain ⟨u,hu⟩ := F.B.onto (φ z)
  obtain ⟨v,hv⟩ := F.C.surj (F.B.obj u)
  let w := (r.comparison.fiber u).symm ⟨v,hv⟩
  refine ⟨ε,hε,hi,⟨z,hz,w.val,(show r.v w.val = F.B.base u from w.property).trans hu⟩,?_⟩
  intro t ht y hy
  obtain ⟨E⟩ := r.markedBall_of_extension h (identify F.i₀ F.C b r.b) hp he hi hc ht hy
  exact ⟨E,E.flag_unique (fun _ hu i ↦ (hi hu i).1) hc ht,
    fun _ hq ↦ E.exists_pivot hq (finBasis ℂ _)⟩

variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {p : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active p.val.support D.boundary.J)

/-- Triviality, rather than finite order, is the relevant condition for this
extension. In particular this equivalence needs no torsion-free hypothesis. -/
theorem resolved_extension_iff (hs : 0 < s) (hsρ : s < ρ)
    (d : C((Fin n → punctured ρ),D.C.ratPt))
    (hT : IsNormalTorus D.w D.boundary.J p (fun i ↦ (ι i).val) (radiusTorus d hs hsρ))
    (I : Set (Fin n)) :
    ExtendsAlong r.v ((⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ :
      C(D.C.ratPt,P.O.ratPt)).comp d) (inclusion I ρ) ↔
      I ⊆ {k | (ι k).val ∉ D.boundary.selected} := by
  let g := (⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ : C(D.C.ratPt,P.O.ratPt)).comp d
  let q := r.route (g (PolyDisc.base n hs hsρ))
  rw [extends_iff_axes I hs hsρ r.hv,Set.subset_def]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  let γ := FundamentalGroup.map g (PolyDisc.base n hs hsρ) (axisClass hs hsρ i)
  exact ((r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains r.x _).trans (Window.monodromy_change r.hv q γ)).symm.trans
      (r.lifted_axis_eq_one_iff_omitted D ι hs hsρ d hT q i)

/-- At a genuine SNC crossing construct the normal plot itself. On the maximal
partly filled box the original effective flag has local holomorphic normalized
bases in each marking. A simultaneous marking on the *whole* box for every
initial frame is equivalent to omission of all active components. -/
theorem exists_resolved_plucker :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (ψ : Cn n → D.Z.ratPt) (φ : Cn n → D.C.ratPt)
        (hp : HolOn φ (puncturedBox n ρ)),
      ψ 0 = p ∧ HolOn ψ (interiorBox n ρ) ∧ Set.InjOn ψ (interiorBox n ρ) ∧
      Set.EqOn (D.w.pt ∘ φ) ψ (puncturedBox n ρ) ∧
      let g := (D.v ≫ π).pt ∘ φ
      let d := (⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ : C(D.C.ratPt,P.O.ratPt)).comp
        (onProduct hp.continuousOn)
      let O := {k | (ι k).val ∉ D.boundary.selected}
      (∀ I, ExtendsAlong r.v d (inclusion I ρ) ↔ I ⊆ O) ∧
      (∀ x ∈ partialBox O ρ, r.HasBallPlucker h g O ρ x) ∧
      ∀ {s : ℝ} (hs : 0 < s) (hsρ : s < ρ),
        (∀ u : r.v ⁻¹' {d (PolyDisc.base n hs hsρ)},
          Nonempty (r.MarkedProduct h (identify F.i₀ F.C b r.b) g hs hsρ u.val)) ↔
          ∀ k, (ι k).val ∉ D.boundary.selected := by
  have := D.inc
  have hsnc : D.Z.π.SNC D.boundary.J := D.μ.over ▸ D.boundary.hs
  have hsup (z : D.Z.X) : z ∈ (Set.range D.w.hom)ᶜ ↔ ∃ i, z ∈ (D.boundary.J i).support := by
    rw [← complement_of_square D.square]
    exact D.boundary.support z
  obtain ⟨ρ,hρ,ψ,φ,hp,h₀,hψ,hinj,he,hT⟩ := exists_normal_plot D.w (hsnc.sncAt _) hsup ι
  let g := (D.v ≫ π).pt ∘ φ
  have hg : HolOn g (puncturedBox n ρ) := fun _ hz ↦ ((D.v ≫ π).regAt_pt _).comp (hp hz)
  obtain ⟨s,hs,hsρ⟩ := exists_between hρ
  have htest := r.resolved_extension_iff D ι hs hsρ _ (hT hs hsρ)
  refine ⟨ρ,hρ,ψ,φ,hp,h₀,hψ,hinj,he,htest,fun _ hx ↦ ?_,?_⟩
  · exact r.hasBallPlucker_of_extension h hg ((htest _).mpr (Set.Subset.refl _)) hx
  · intro t ht htρ
    let q := r.route (onProduct hg.continuousOn (PolyDisc.base n ht htρ))
    refine (r.markedProduct_iff_monodromy h (identify F.i₀ F.C b r.b) hg ht htρ q).trans ?_
    exact forall_congr' fun i ↦ r.lifted_axis_eq_one_iff_omitted D ι ht htρ _ (hT ht htρ) q i

end SelectedFrame.Restriction

/-! ### Full SNC neighbourhoods away from the selected boundary

We keep the tangential coordinates of the SNC chart. First lift the contraction
of the tangential ball, using the actual marking on the normal slice as initial
data. Only the flag, not that marking, is extended across the missing planes.
Finally return to the resolved space using both inverse identities of its chart.
-/
namespace PolyDisc
open Metric LocalFrames
open scoped unitInterval
set_option maxHeartbeats 5000000
variable {n d : ℕ} {ρ : ℝ} {b : Cn d}

/-- Normal polydisc with the tangential coordinates retained. -/
def tube (n : ℕ) (b : Cn d) (ρ : ℝ) := interiorBox n ρ ×ˢ ball b ρ

def starTube (n : ℕ) (b : Cn d) (ρ : ℝ) := puncturedBox n ρ ×ˢ ball b ρ

theorem open_tube : IsOpen (tube n b ρ) := open_interiorBox.prod isOpen_ball

theorem open_starTube : IsOpen (starTube n b ρ) := open_puncturedBox.prod isOpen_ball

theorem starTube_subset : starTube n b ρ ⊆ tube n b ρ :=
  fun _ hz ↦ ⟨fun i ↦ (hz.1 i).2,hz.2⟩

theorem starTube_pathConnected (hρ : 0 < ρ) : IsPathConnected (starTube n b ρ) := by
  let : PathConnectedSpace (punctured ρ) := Disc.pathConnected hρ
  have eq : Set.range (unmark (n := n) (ρ := ρ)) = puncturedBox n ρ := by
    ext z
    exact ⟨fun ⟨t,ht⟩ ↦ ht ▸ unmark_mem t,fun hz ↦ ⟨fun i ↦ ⟨z i,hz i⟩,rfl⟩⟩
  unfold starTube
  rw [← eq]
  exact (isPathConnected_range continuous_unmark).prod
    ((convex_ball b ρ).isPathConnected ⟨b,mem_ball_self hρ⟩)

theorem tube_subset_closure : tube n b ρ ⊆ closure (starTube n b ρ) := by
  let S : Set (Cn n) := Set.univ.pi fun _ ↦ ({0}ᶜ : Set ℂ)
  have hd : Dense (S ×ˢ (Set.univ : Set (Cn d))) :=
    (dense_pi _ (fun _ _ ↦ dense_compl_singleton _)).prod dense_univ
  intro z hz
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨w,hw,hwU,hw'⟩ := hd.inter_nhds_nonempty (inter_mem hU (open_tube.mem_nhds hz))
  exact ⟨w,hwU,fun i ↦ ⟨hw.1 i (Set.mem_univ _),(hw'.1 i)⟩,hw'.2⟩

/-- Extend the normal marking in the *tangential* directions by the covering
homotopy property, keeping its value on the whole central slice fixed. -/
theorem lift_tangential {X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {v : V → X} (hv : IsCoveringMap v) {g : Cn n × Cn d → X} (hρ : 0 < ρ)
    (hg : ContinuousOn g (starTube n b ρ)) (lift₀ : C((Fin n → punctured ρ),V))
    (he : ∀ t, v (lift₀ t) = g (unmark t,b)) :
    ∃ f : Cn n × Cn d → V, ContinuousOn f (starTube n b ρ) ∧
      Set.EqOn (v ∘ f) g (starTube n b ρ) ∧ ∀ t, f (unmark t,b) = lift₀ t := by
  let U := starTube n b ρ
  let p : U → (Fin n → punctured ρ) := fun z i ↦ ⟨z.val.1 i,z.property.1 i⟩
  have hp : Continuous p := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val.fst).subtype_mk _
  let f₀ : C(U,V) := ⟨lift₀ ∘ p,lift₀.continuous.comp hp⟩
  let A : I × U → Cn n × Cn d := fun z ↦
    (z.2.val.1,(1 - z.1.val) • b + z.1.val • z.2.val.2)
  have hA : Continuous A := by unfold A; fun_prop
  have hi (z : I × U) : A z ∈ U := ⟨z.2.property.1,
    (convex_ball b ρ) (mem_ball_self hρ) z.2.property.2
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)⟩
  let H : C(I × U,X) := ⟨g ∘ A,hg.comp_continuous hA hi⟩
  have h₀ (z : U) : H (0,z) = v (f₀ z) := by
    change g (A (0,z)) = v (lift₀ (p z))
    rw [he,show unmark (p z) = z.val.1 from rfl]
    simp [A]
  let L := hv.liftHomotopy H f₀ h₀
  have hL (t : I) (z : U) : v (L (t,z)) = g (A (t,z)) :=
    congrFun (hv.liftHomotopy_lifts H f₀ h₀) (t,z)
  let k : U → V := fun z ↦ L (1,z)
  obtain ⟨s,hs,hsρ⟩ := exists_between hρ
  let f := Function.extend (Subtype.val : U → Cn n × Cn d) k
    (fun _ ↦ lift₀ (PolyDisc.base n hs hsρ))
  have ef (z : U) : f z.val = k z := Subtype.val_injective.extend_apply _ _ _
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩
  · rw [show U.domRestrict f = k from funext ef]
    exact L.continuous.comp (continuous_const.prodMk continuous_id)
  · intro t ht
    let z : U := ⟨t,ht⟩
    change v (f z.val) = g z.val
    rw [ef,show k z = L (1,z) from rfl,hL]
    simp [A]
  · intro t
    let z : U := ⟨(unmark t,b),unmark_mem t,mem_ball_self hρ⟩
    have eq : (fun i : I ↦ L (i,z)) = (fun _ : I ↦ f₀ z) := by
      apply hv.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const _ 0 (hv.liftHomotopy_zero H f₀ h₀ z)
      refine funext fun i ↦ (hL i z).trans ?_
      change g (unmark t,(1 - i.val) • b + i.val • b) = v (lift₀ t)
      rw [Convex.combo_self (sub_add_cancel _ _),he]
    exact (ef z).trans (congrFun eq 1)

/-- Transport the prescribed value back to the reference fibre. Uniqueness of
path lifting then gives the desired value at the new basepoint. -/
theorem rebase_lifts {T X V : Type} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace V] {U : Set T} {v : V → X} {g : T → X} {z : T}
    (hv : IsCoveringMap v) (hc : IsPathConnected U) (hg : ContinuousOn g U) (hz : z ∈ U)
    (h : ∀ y, v y = g z → ∃ f : T → V, ContinuousOn f U ∧ Set.EqOn (v ∘ f) g U ∧ f z = y)
    (x : T) (hx : x ∈ U) (y : V) (hy : v y = g x) :
    ∃ f : T → V, ContinuousOn f U ∧ Set.EqOn (v ∘ f) g U ∧ f x = y := by
  obtain ⟨γ,hγ⟩ := hc.joinedIn x hx z hz
  let p : C(I,X) := ⟨g ∘ γ,hg.comp_continuous γ.continuous hγ⟩
  have h₀ : p 0 = v y := (congrArg g γ.source).trans hy.symm
  let L := hv.liftPath p y h₀
  have e (t : I) : v (L t) = g (γ t) := congrFun (hv.liftPath_lifts p y h₀) t
  obtain ⟨f,hf,he,hz'⟩ := h (L 1) ((e 1).trans (congrArg g γ.target))
  have eq : f ∘ γ = ⇑L := hv.eq_of_comp_eq (hf.comp_continuous γ.continuous hγ) L.continuous
    (funext fun t ↦ (he (hγ t)).trans (e t).symm) 1 ((congrArg f γ.target).trans hz')
  exact ⟨f,hf,he,(congrArg f γ.source.symm).trans
    ((congrFun eq 0).trans (hv.liftPath_zero p y h₀))⟩

/-- An actual SNC coordinate box with a holomorphic inverse into the open
part. The last field links its central slice to the chosen inertia tests. -/
structure CrossingChart {Z A : SchFT ℂ} (j : A ⟶ Z) {ι : Type} (D : ι → Z.X.IdealSheafData)
    (y : Z.ratPt) (l : Fin n → ι) where
  dim : ℕ
  e : Analytic.Chart Z.ratPt (Cn n × Cn dim)
  centre : y ∈ e.source
  zero : (e y).1 = 0
  radius : ℝ
  pos : 0 < radius
  range : tube n (e y).2 radius ⊆ e.target
  u : Cn n × Cn dim → A.ratPt
  hol : HolOn u (starTube n (e y).2 radius)
  left : ∀ t ∈ starTube n (e y).2 radius, j.pt (u t) = e.symm t
  back : ∀ x, j.pt x ∈ e.source → e (j.pt x) ∈ tube n (e y).2 radius →
    e (j.pt x) ∈ starTube n (e y).2 radius ∧ u (e (j.pt x)) = x
  torus : ∀ {s : ℝ} (hs : 0 < s) (hsρ : s < radius),
    let g := fun z : Cn n ↦ u (z,(e y).2)
    let hc : ContinuousOn g (puncturedBox n radius) := hol.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz,mem_ball_self pos⟩)
    IsNormalTorus j D y l (radiusTorus (onProduct hc) hs hsρ)

variable {Z A : SchFT ℂ} {j : A ⟶ Z} {ι : Type} {D : ι → Z.X.IdealSheafData}
    {y : Z.ratPt} {l : Fin n → ι}

namespace CrossingChart
variable (C : CrossingChart j D y l)

/-- The neighbourhood lives in the resolved space, not in a transverse slice. -/
def patch : Set Z.ratPt := C.e.source ∩ C.e ⁻¹' tube n (C.e y).2 C.radius

theorem open_patch : IsOpen C.patch := by
  have hc : ContinuousOn C.e C.e.source := fun _ hx ↦ (C.e.regAt hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage C.e.open_source open_tube

theorem mem_patch : y ∈ C.patch := by
  refine ⟨C.centre,?_,mem_ball_self C.pos⟩
  rw [C.zero]
  exact fun i ↦ by simpa using C.pos

theorem symm_mem {z} (hz : z ∈ tube n (C.e y).2 C.radius) : C.e.symm z ∈ C.patch := by
  refine ⟨C.e.map_target (C.range hz),?_⟩
  rw [Set.mem_preimage,C.e.right_inv (C.range hz)]
  exact hz

theorem u_mem {z} (hz : z ∈ starTube n (C.e y).2 C.radius) : j.pt (C.u z) ∈ C.patch := by
  rw [C.left _ hz]
  exact C.symm_mem (starTube_subset hz)

theorem coord {x} (hx : j.pt x ∈ C.patch) :
    C.e (j.pt x) ∈ starTube n (C.e y).2 C.radius ∧ C.u (C.e (j.pt x)) = x :=
  C.back _ hx.1 hx.2

theorem preimage_pathConnected : IsPathConnected (j.pt ⁻¹' C.patch) := by
  have e : j.pt ⁻¹' C.patch = C.u '' starTube n (C.e y).2 C.radius := by
    ext x
    refine ⟨fun hx ↦ ⟨_,C.coord hx⟩,?_⟩
    rintro ⟨_,ht,rfl⟩
    exact C.u_mem ht
  rw [e]
  exact (starTube_pathConnected C.pos).image' C.hol.continuousOn

theorem patch_dense : C.patch ⊆ closure (C.patch ∩ Set.range j.pt) := by
  intro x hx
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have hh := (C.e.symm_regAt (C.range hx.2)).continuousAt
  have hm : C.e.symm ⁻¹' U ∈ 𝓝 (C.e x) := hh.preimage_mem_nhds (by rw [C.e.left_inv hx.1]; exact hu)
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_nhds.mp (tube_subset_closure hx.2) _ hm
  exact ⟨_,hz,C.symm_mem (starTube_subset ht),C.u z,C.left _ ht⟩

/-- Extend a flag in all coordinates and transfer horizontality to *every*
smooth test chart of the resolved space. -/
theorem extend_flag {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {q : Cn n × Cn C.dim → Flag M}
    (hq : ∀ z ∈ starTube n (C.e y).2 C.radius, Horizontal (fun w ↦ (q w).fil) z) :
    ∃ Q : Z.ratPt → Flag M, HolOn Q C.patch ∧ ChartHorizontal C.patch Q ∧
      ∀ x, j.pt x ∈ C.patch → Q (j.pt x) = q (C.e (j.pt x)) := by
  let l' : Fin n → (Cn n × Cn C.dim) →L[ℂ] ℂ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _)
  have hl (i) (_ : i ∈ Finset.univ) : l' i ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun f : (Cn n × Cn C.dim) →L[ℂ] ℂ ↦ f (fun _ ↦ 1,0)) h :
      (1 : ℂ) = 0)
  obtain ⟨Q,he,hQ,_⟩ := Higgs.Plucker.extend_hyperplanes (F := q) Finset.univ hl
    (open_tube (n := n) (b := (C.e y).2) (ρ := C.radius)) (fun z hz hn ↦
      hq z ⟨fun i ↦ ⟨hn i (Finset.mem_univ _),hz.1 i⟩,hz.2⟩)
  refine ⟨Q ∘ C.e,?_,?_,fun x hx ↦ he _ hx.2 (fun i _ ↦ ((C.coord hx).1.1 i).1)⟩
  · intro x hx
    exact (flag_horizontal_hol ((open_tube.eventually_mem hx.2).mono hQ)).comp (C.e.regAt hx.1)
  · intro k c z hz hx
    exact (hQ _ hx.2).comp (φ := C.e ∘ c.symm) (((C.e.regAt hx.1).comp
      (c.symm_regAt hz)).analyticAt)

end CrossingChart

theorem exists_crossingChart (j : A ⟶ Z) [IsOpenImmersion j.hom]
    (hs : Z.π.SNCAt y.val.support D)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D) :
    ∀ {N : Set Z.ratPt}, N ∈ 𝓝 y → ∃ C : CrossingChart j D y (fun i ↦ (a i).val), C.patch ⊆ N := by
  intro N hN
  obtain ⟨w,d,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  obtain ⟨u,hu,hl,_,hb⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  have hN' : e.symm ⁻¹' N ∈ 𝓝 (e y) := (e.symm_regAt (e.map_source hx)).continuousAt.preimage_mem_nhds
    (by rw [e.left_inv hx]; exact hN)
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) hN')
  let b := (e y).2
  have hr : tube n b t ⊆ e.target ∩ e.symm ⁻¹' N := by
    intro z h
    apply hsub
    rw [mem_ball,Prod.dist_eq,max_lt_iff,hz,dist_zero_right]
    exact ⟨(pi_norm_lt_iff ht).mpr h.1,h.2⟩
  have htgt : tube n b t ⊆ e.target := fun _ h ↦ (hr h).1
  have hin : starTube n b t ⊆ Arc.normalLocus e :=
    fun _ h ↦ ⟨htgt (starTube_subset h),fun i ↦ (h.1 i).1⟩
  have hc := hu.mono hin
  have hp : HolOn u (starTube n b t) := by
    intro z h
    obtain ⟨c,hc',he',_⟩ := (j.holIsoAt_pt (u z)).exists_chart_subset Filter.univ_mem
    have ht' : e.symm z ∈ c.target := by
      rw [← hl _ (hin h),← he']
      exact c.map_source hc'
    apply ((c.symm_regAt ht').comp (e.symm_regAt (hin h).1)).congr
    filter_upwards [open_starTube.eventually_mem h,
      (open_starTube.continuousOn_iff.mp hc h).eventually (c.open_source.eventually_mem hc')]
      with v hv hv'
    change c.symm (e.symm v) = u v
    rw [← hl _ (hin hv),← he']
    exact c.left_inv hv'
  refine ⟨⟨d,e,hx,hz,t,ht,htgt,u,hp,fun z h ↦ hl _ (hin h),?_,?_⟩,?_⟩
  · intro x h h'
    obtain ⟨hn,he'⟩ := hb x h
    exact ⟨⟨fun i ↦ ⟨hn.2 i,h'.1 i⟩,h'.2⟩,he'⟩
  · intro s hs' hsρ
    let χ : ℂ × (Fin n → ℂ) → A.ratPt := fun p ↦ u (p.2,b)
    have hχ : ContinuousOn χ (domain n t) := hc.comp
      (continuous_snd.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h.2,mem_ball_self ht⟩)
    obtain ⟨g⟩ := normalGerm_of_inverse (j := j) (D := D) (l := fun i ↦ (a i).val)
      (χ := χ) w e hx hz hw heq ht (fun p h ↦ hl _ (hin ⟨h.2,mem_ball_self ht⟩))
    exact radiusTorus_normal hχ g hs' hsρ
  · intro z h
    have hz' : e.symm (e z) ∈ N := (hr h.2).2
    rwa [e.left_inv h.1] at hz'

end PolyDisc

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {p : D.Z.ratPt} (ι : Fin n ≃ Scheme.Hom.active p.val.support D.boundary.J)
    (C : CrossingChart D.w D.boundary.J p (fun i ↦ (ι i).val))

/-- All initial markings can be continued on the original open part of a
neighbourhood. No action on a hypothetical boundary fibre is used here. -/
def AllMarkings (W : Set D.Z.ratPt) : Prop :=
  ∀ x, D.w.pt x ∈ W → ∀ y, r.v y = (D.v ≫ π).pt x →
    ∃ τ : D.C.ratPt → r.V, ContinuousOn τ (D.w.pt ⁻¹' W) ∧
      Set.EqOn (r.v ∘ τ) (D.v ≫ π).pt (D.w.pt ⁻¹' W) ∧ τ x = y

/-- Exact obstruction for the full chart: a selected component through the
centre precludes *all* based markings taken together, not necessarily every
individual marking. No torsion-freeness is needed. -/
theorem crossing_lifts_iff : r.AllMarkings D C.patch ↔ p.val.support ∉ D.boundary.divisor := by
  let c := (C.e p).2
  let U := starTube n c C.radius
  let g := (D.v ≫ π).pt ∘ C.u
  have hg : ContinuousOn g U := (D.v ≫ π).continuous_pt _ |>.comp_continuousOn C.hol.continuousOn
  let d : ContinuousMap (Fin n → punctured C.radius) D.C.ratPt :=
    onProduct (φ := fun z ↦ C.u (z,c)) (C.hol.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz,mem_ball_self C.pos⟩))
  let g₀ := (⟨(D.v ≫ π).pt,(D.v ≫ π).continuous_pt _⟩ : ContinuousMap D.C.ratPt P.O.ratPt).comp d
  obtain ⟨s,hs,hsρ⟩ := exists_between C.pos
  let t₀ := PolyDisc.base n hs hsρ
  let q := r.route (g₀ t₀)
  have haxis : (∀ u : r.v ⁻¹' {g₀ t₀}, ∃ τ : ContinuousMap (Fin n → punctured C.radius) r.V,
      τ t₀ = u.val ∧ ∀ t, r.v (τ t) = g₀ t) ↔ p.val.support ∉ D.boundary.divisor := by
    have hm : (∀ i, (ι i).val ∉ D.boundary.selected) ↔ p.val.support ∉ D.boundary.divisor := by
      constructor
      · rintro h ⟨k,hk⟩
        obtain ⟨i,hi⟩ := ι.surjective ⟨k.val,hk⟩
        exact h i (by rw [hi]; exact k.property)
      · exact fun h i hi ↦ h ⟨⟨(ι i).val,hi⟩,(ι i).property⟩
    rw [← hm]
    simp only [t₀,based_lift_iff_axes r.hv hs hsρ g₀]
    rw [forall_comm]
    refine forall_congr' fun i ↦ ?_
    let γ := FundamentalGroup.map g₀ t₀ (axisClass hs hsρ i)
    exact ((r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
      r.hv r.chains r.x _).trans (Window.monodromy_change r.hv q γ)).symm.trans
      (r.lifted_axis_eq_one_iff_omitted D ι hs hsρ d (C.torus hs hsρ) q i)
  have hd (t) : D.w.pt (d t) ∈ C.patch := C.u_mem ⟨unmark_mem t,mem_ball_self C.pos⟩
  rw [← haxis]
  constructor
  · intro h y
    obtain ⟨τ,hτ,he,hb⟩ := h _ (hd t₀) y.val y.property
    exact ⟨⟨τ ∘ d,hτ.comp_continuous d.continuous hd⟩,hb,fun t ↦ he (hd t)⟩
  · intro h x hx y hy
    let z₀ := (unmark t₀,c)
    have h₀ : z₀ ∈ U := ⟨unmark_mem t₀,mem_ball_self C.pos⟩
    have lifts (a : r.V) (ha : r.v a = g z₀) :
        ∃ f, ContinuousOn f U ∧ Set.EqOn (r.v ∘ f) g U ∧ f z₀ = a := by
      obtain ⟨τ,hb,he⟩ := h ⟨a,ha⟩
      obtain ⟨f,hf,he',hb'⟩ := lift_tangential r.hv C.pos hg τ he
      exact ⟨f,hf,he',(hb' t₀).trans hb⟩
    have hy' : r.v y = g (C.e (D.w.pt x)) :=
      hy.trans (congrArg (D.v ≫ π).pt (C.coord hx).2.symm)
    obtain ⟨f,hf,he,hb⟩ := rebase_lifts r.hv (starTube_pathConnected C.pos) hg h₀ lifts
      _ (C.coord hx).1 y hy'
    have hc : ContinuousOn (C.e ∘ D.w.pt) (D.w.pt ⁻¹' C.patch) := fun _ hz ↦
      ((C.e.regAt hz.1).comp (D.w.regAt_pt _)).continuousAt.continuousWithinAt
    refine ⟨f ∘ C.e ∘ D.w.pt,hf.comp hc (fun _ ht ↦ (C.coord ht).1),?_,hb⟩
    exact fun _ ht ↦ (he (C.coord ht).1).trans (congrArg (D.v ≫ π).pt (C.coord ht).2)

/-- A marking on the original open part, with the horizontal effective flag
on the actual resolved neighbourhood. The values of `frame` off the indicated
preimage, and of `flag` off `W`, carry no assertion. -/
structure MarkedPatch (W : Set D.Z.ratPt) (x : D.C.ratPt) (y : r.V) where
  frame : D.C.ratPt → r.V
  cont : ContinuousOn frame (D.w.pt ⁻¹' W)
  based : frame x = y
  covers : Set.EqOn (r.v ∘ frame) (D.v ≫ π).pt (D.w.pt ⁻¹' W)
  flag : D.Z.ratPt → Flag (r.markedModel h a y)
  hol : HolOn flag W
  horizontal : ChartHorizontal W flag
  filtration : ∀ t, D.w.pt t ∈ W → (flag (D.w.pt t)).fil = r.markedFil h a (frame t)

omit [IsOpenImmersion j.hom] in
/-- The extension is obtained directly from a marking, without a regularity
hypothesis on the representative of a flag, a limit, or a Plücker evaluation. -/
theorem markedPatch_of_lift {x : D.C.ratPt} {y : r.V} (hx : D.w.pt x ∈ C.patch)
    (τ : D.C.ratPt → r.V) (hc : ContinuousOn τ (D.w.pt ⁻¹' C.patch))
    (he : Set.EqOn (r.v ∘ τ) (D.v ≫ π).pt (D.w.pt ⁻¹' C.patch)) (hb : τ x = y) :
    Nonempty (r.MarkedPatch h a D C.patch x y) := by
  classical
  let T := D.w.pt ⁻¹' C.patch
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    C.preimage_pathConnected.isConnected.isPreconnected
  have hf (t) (ht : t ∈ T) : r.markedPairing b y = r.markedPairing b (τ t) := by
    rw [← hb]
    exact ((r.markedPairing_flat h).comp_continuous
      (continuousOn_iff_continuous_domRestrict.mp hc)).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨t,ht⟩
  let U := starTube n (C.e p).2 C.radius
  let q : Cn n × Cn C.dim → Flag (r.markedModel h a y) := fun t ↦
    if ht : t ∈ U then ⟨_,r.marked_positive h a (hf _ (C.u_mem ht))⟩
    else ⟨_,r.marked_positive h a rfl⟩
  have eq (t) (ht : t ∈ U) : (q t).fil = r.markedFil h a (τ (C.u t)) := by
    simp only [q,dite_eq_left ht]
  have hc' : ContinuousOn (τ ∘ C.u) U := hc.comp C.hol.continuousOn (fun _ ht ↦ C.u_mem ht)
  have hh (t) (ht : t ∈ U) : Horizontal (fun w ↦ (q w).fil) t := by
    have hd : HolAt (r.v ∘ τ ∘ C.u) t := by
      apply (((D.v ≫ π).regAt_pt _).comp (C.hol ht)).congr
      exact (open_starTube.eventually_mem ht).mono fun _ hw ↦ (he (C.u_mem hw)).symm
    exact (r.marked_horizontal_plot h a (open_starTube.continuousOn_iff.mp hc' ht) hd).congr
      ((open_starTube.eventually_mem ht).mono fun w hw ↦ (eq w hw).symm)
  obtain ⟨Q,hQ,hH,hq⟩ := C.extend_flag (q := q) hh
  refine ⟨τ,hc,hb,he,Q,hQ,hH,fun t ht ↦ ?_⟩
  rw [hq _ ht,eq _ (C.coord ht).1,(C.coord ht).2]

namespace MarkedPatch
variable {r h a D} {W : Set D.Z.ratPt} {x : D.C.ratPt} {y : r.V}
    (E : r.MarkedPatch h a D W x y)

omit [IsOpenImmersion j.hom] in
/-- The frame is unique on the original open part, and the flag is unique
on the full neighbourhood, when both have the same starting marking. -/
theorem unique (hc : IsPreconnected (D.w.pt ⁻¹' W)) (hd : W ⊆ closure (W ∩ Set.range D.w.pt))
    (hx : D.w.pt x ∈ W) (E' : r.MarkedPatch h a D W x y) :
    Set.EqOn E.frame E'.frame (D.w.pt ⁻¹' W) ∧ Set.EqOn E.flag E'.flag W := by
  let T := D.w.pt ⁻¹' W
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hc
  have ef : T.domRestrict E.frame = T.domRestrict E'.frame := r.hv.eq_of_comp_eq
    (continuousOn_iff_continuous_domRestrict.mp E.cont)
    (continuousOn_iff_continuous_domRestrict.mp E'.cont)
    (funext fun t ↦ (E.covers t.property).trans (E'.covers t.property).symm)
    ⟨x,hx⟩ (E.based.trans E'.based.symm)
  have eq : Set.EqOn E.frame E'.frame T := fun t ht ↦ congrFun ef ⟨t,ht⟩
  refine ⟨eq,Set.EqOn.of_subset_closure ?_ E.hol.continuousOn E'.hol.continuousOn
    Set.inter_subset_left hd⟩
  rintro _ ⟨ht,t,rfl⟩
  have hfil : (E.flag (D.w.pt t)).fil = (E'.flag (D.w.pt t)).fil := by
    rw [E.filtration _ ht,E'.filtration _ ht,eq (show t ∈ T from ht)]
  generalize E.flag (D.w.pt t) = v, E'.flag (D.w.pt t) = w at hfil ⊢
  cases v; cases w; congr

omit [IsOpenImmersion j.hom] in
theorem exists_pivot (ho : IsOpen W) {z : D.Z.ratPt} (hz : z ∈ W)
    {k : ℕ} (d : Basis (Fin k) ℂ B) : ∃ i, ∀ᶠ t in 𝓝 z, LocalPivot E.flag z d i t :=
  exists_localPivot ((ho.eventually_mem hz).mono fun _ ht ↦ E.hol ht) d

end MarkedPatch

/-- No reference to a choice of coordinates, normal plot, marking, branch
of the period map, or chart minor occurs in the input. -/
def HasPatchPlucker (W : Set D.Z.ratPt) : Prop :=
  let a₀ := identify F.i₀ F.C b r.b
  let d := finBasis ℂ (chartSpace G b F.A F.q F.i₀)
  IsOpen W ∧ IsPathConnected (D.w.pt ⁻¹' W) ∧ W ⊆ closure (W ∩ Set.range D.w.pt) ∧
    (∃ x, D.w.pt x ∈ W ∧ ∃ y, r.v y = (D.v ≫ π).pt x) ∧
    ∀ x, D.w.pt x ∈ W → ∀ y, r.v y = (D.v ≫ π).pt x →
      ∃ E : r.MarkedPatch h a₀ D W x y,
        (∀ E' : r.MarkedPatch h a₀ D W x y,
          Set.EqOn E.frame E'.frame (D.w.pt ⁻¹' W) ∧ Set.EqOn E.flag E'.flag W) ∧
        ∀ z ∈ W, ∃ i, ∀ᶠ t in 𝓝 z, LocalPivot E.flag z d i t

theorem crossing_plucker_iff :
    r.HasPatchPlucker h D C.patch ↔ p.val.support ∉ D.boundary.divisor := by
  rw [← r.crossing_lifts_iff D ι C]
  constructor
  · intro hp x hx y hy
    obtain ⟨E,_⟩ := hp.2.2.2.2 x hx y hy
    exact ⟨E.frame,E.cont,E.covers,E.based⟩
  · intro hm
    obtain ⟨x,hx⟩ := C.preimage_pathConnected.nonempty
    obtain ⟨u,hu⟩ := F.B.onto ((D.v ≫ π).pt x)
    obtain ⟨v,hv⟩ := F.C.surj (F.B.obj u)
    let w := (r.comparison.fiber u).symm ⟨v,hv⟩
    refine ⟨C.open_patch,C.preimage_pathConnected,C.patch_dense,
      ⟨x,hx,w.val,(show r.v w.val = F.B.base u from w.property).trans hu⟩,?_⟩
    intro t ht y hy
    obtain ⟨τ,hc,he,hb⟩ := hm t ht y hy
    obtain ⟨E⟩ := r.markedPatch_of_lift h (identify F.i₀ F.C b r.b) D ι C ht τ hc he hb
    exact ⟨E,E.unique C.preimage_pathConnected.isConnected.isPreconnected C.patch_dense ht,
      fun _ hz ↦ E.exists_pivot C.open_patch hz (finBasis ℂ _)⟩

omit [IsOpenImmersion j.hom] in
/-- Arbitrarily small SNC neighbourhoods on the resolved sheet. -/
theorem resolved_crossingChart {N : Set D.Z.ratPt} (hN : N ∈ 𝓝 p) :
    ∃ (n : ℕ) (ι : Fin n ≃ Scheme.Hom.active p.val.support D.boundary.J)
      (C : CrossingChart D.w D.boundary.J p (fun i ↦ (ι i).val)), C.patch ⊆ N := by
  have := D.inc
  have hsnc : D.Z.π.SNC D.boundary.J := D.μ.over ▸ D.boundary.hs
  have hsup (z : D.Z.X) : z ∈ (Set.range D.w.hom)ᶜ ↔ ∃ i, z ∈ (D.boundary.J i).support := by
    rw [← complement_of_square D.square]
    exact D.boundary.support z
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active p.val.support D.boundary.J)
  exact ⟨n,e.symm,exists_crossingChart D.w (hsnc.sncAt _) hsup e.symm hN⟩

/-- An intrinsic test, quantifying over ordinary neighbourhoods, not charts.
Necessity uses the actual inertia of a smaller chart inside the given one. -/
theorem neighbourhood_markings_iff :
    (∃ W ∈ 𝓝 p, r.AllMarkings D W) ↔ p.val.support ∉ D.boundary.divisor := by
  constructor
  · rintro ⟨W,hW,h⟩
    obtain ⟨_,ι,C,hC⟩ := resolved_crossingChart D hW
    apply (r.crossing_lifts_iff D ι C).mp
    intro x hx y hy
    obtain ⟨τ,hc,he,hb⟩ := h x (hC hx) y hy
    have hi : D.w.pt ⁻¹' C.patch ⊆ D.w.pt ⁻¹' W := Set.preimage_mono hC
    exact ⟨τ,hc.mono hi,he.mono hi,hb⟩
  · intro hp
    obtain ⟨_,ι,C,_⟩ := resolved_crossingChart D (Filter.univ_mem : Set.univ ∈ 𝓝 p)
    exact ⟨C.patch,C.open_patch.mem_nhds C.mem_patch,(r.crossing_lifts_iff D ι C).mpr hp⟩

/-- On the complement of the selected divisor there is a basis of genuine
open neighbourhoods carrying local Plücker data, simultaneously for each
prescribed frame on the original open part. -/
theorem exists_neighbourhood_plucker (hp : p.val.support ∉ D.boundary.divisor)
    {N : Set D.Z.ratPt} (hN : N ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ N ∧ (∀ z ∈ W, z.val.support ∉ D.boundary.divisor) ∧
      r.HasPatchPlucker h D W := by
  have hs : Continuous (fun z : D.Z.ratPt ↦ z.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  have ho : IsOpen {z : D.Z.ratPt | z.val.support ∉ D.boundary.divisor} :=
    D.boundary.crossings.nc.isClosed.isOpen_compl.preimage hs
  obtain ⟨_,ι,C,hC⟩ := resolved_crossingChart D (inter_mem hN (ho.mem_nhds hp))
  exact ⟨C.patch,C.open_patch.mem_nhds C.mem_patch,fun _ hz ↦ (hC hz).1,
    fun _ hz ↦ (hC hz).2,(r.crossing_plucker_iff h D ι C).mpr hp⟩

/-- The sharp local criterion is for all starting markings; it does not
assert the existence of sections of a globally algebraic line bundle. -/
theorem neighbourhood_plucker_iff :
    (∃ W ∈ 𝓝 p, r.HasPatchPlucker h D W) ↔ p.val.support ∉ D.boundary.divisor := by
  constructor
  · rintro ⟨W,hW,hw⟩
    refine (r.neighbourhood_markings_iff D).mp ⟨W,hW,?_⟩
    intro x hx y hy
    obtain ⟨E,_⟩ := hw.2.2.2.2 x hx y hy
    exact ⟨E.frame,E.cont,E.covers,E.based⟩
  · intro hp
    obtain ⟨W,hW,_,_,hw⟩ := r.exists_neighbourhood_plucker h D hp Filter.univ_mem
    exact ⟨W,hW,hw⟩

/-! ### Changes of marking across the omitted components

On a sufficiently small resolved chart the original open part is connected, even at an
intersection of omitted branches. Use this to extend the real change of frame itself, not
just its action on the flag. Uniqueness is tested on the original open part. In particular
we do not divide by a flag stabilizer or suppose that it acts trivially on determinants.
-/

local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => chartSpace G b F.A F.q F.i₀

/-- A graph chart for the extended effective filtration. The original flat section and
its base point live over the open part only. The graph centre need not be there. -/
structure ResolvedPluckerChart where
  W : Set D.Z.ratPt
  opened : IsOpen W
  off : ∀ t ∈ W, t.val.support ∉ D.boundary.divisor
  connected : IsPreconnected (D.w.pt ⁻¹' W)
  x : D.C.ratPt
  hx : D.w.pt x ∈ W
  y : r.V
  coord : E₀ ≃ₗ[ℂ] (ℂ ⊗[ℝ] N₀)
  patch : r.MarkedPatch h coord D W x y
  center : D.Z.ratPt
  mem : center ∈ W

namespace ResolvedPluckerChart
variable {r h D} (I K T : r.ResolvedPluckerChart h D)

/-- Domain of the actual graph basis, possibly smaller than the marking patch. -/
def domain : Set D.Z.ratPt := I.W ∩ I.patch.flag ⁻¹' (I.patch.flag I.center).hood

omit [IsOpenImmersion j.hom] in
theorem open_domain : IsOpen I.domain :=
  I.patch.hol.continuousOn.isOpen_inter_preimage I.opened (I.patch.flag I.center).open_hood

omit [IsOpenImmersion j.hom] in
theorem mem_domain : I.center ∈ I.domain := ⟨I.mem,(I.patch.flag I.center).mem_hood⟩

omit [IsOpenImmersion j.hom] in
theorem in_graph (hp : p ∈ I.domain) : I.patch.flag p ∈ (I.patch.flag I.center).hood := hp.2

/-- No existence hypothesis on local coordinates, markings or determinants. -/
theorem through (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
    (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {p : D.Z.ratPt} (hp : p.val.support ∉ D.boundary.divisor) {U : Set D.Z.ratPt}
    (hU : U ∈ 𝓝 p) : ∃ I : r.ResolvedPluckerChart h D, I.center = p ∧ I.domain ⊆ U := by
  obtain ⟨W,hW,sub,off,ho,hc,_,⟨x,hx,y,hy⟩,lift⟩ := r.exists_neighbourhood_plucker h D hp hU
  obtain ⟨Q,_⟩ := lift x hx y hy
  exact ⟨⟨W,ho,off,hc.isConnected.isPreconnected,x,hx,y,_,Q,p,mem_of_mem_nhds hW⟩,
    rfl,fun _ ht ↦ sub ht.1⟩

theorem covers (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
    (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m) :
    (⋃ I : r.ResolvedPluckerChart h D, I.domain) =
      {p : D.Z.ratPt | p.val.support ∉ D.boundary.divisor} := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨I,hp⟩
    exact I.off p hp.1
  · intro hp
    obtain ⟨I,rfl,_⟩ := through r h D hp Filter.univ_mem
    exact ⟨I,I.mem_domain⟩

omit [IsOpenImmersion j.hom]

/-- The nonempty open part of a small SNC chart witnesses every neighbourhood test. -/
theorem meets {q : D.Z.ratPt → Prop} (hq : ∀ᶠ z in 𝓝 p, q z) : ∃ t, q (D.w.pt t) := by
  obtain ⟨_,_,C,hC⟩ := resolved_crossingChart D (show {z | q z} ∈ 𝓝 p from hq)
  obtain ⟨t,ht⟩ := C.preimage_pathConnected.nonempty
  exact ⟨t,hC ht⟩

/-- The actual point of the descended frame cover over `t`. -/
def lift {t : D.C.ratPt} (ht : D.w.pt t ∈ I.W) : r.v ⁻¹' {(D.v ≫ π).pt t} :=
  ⟨I.patch.frame t,I.patch.covers ht⟩

/-- Read a real transition on a neighbourhood using only original fibres. -/
def Reads (p : D.Z.ratPt) (d : N₀ ≃ₗ[ℝ] N₀) : Prop :=
  ∀ᶠ z in 𝓝 p, ∀ t, D.w.pt t = z → ∃ (hi : D.w.pt t ∈ I.W) (hk : D.w.pt t ∈ K.W),
    r.frameChange (I.lift hi) (K.lift hk) = d

theorem reads_unique {d d' : N₀ ≃ₗ[ℝ] N₀} (hd : I.Reads K p d) (hd' : I.Reads K p d') :
    d = d' := by
  obtain ⟨t,ht,ht'⟩ := meets (D := D) (Filter.Eventually.and hd hd')
  obtain ⟨_,_,he⟩ := ht t rfl
  obtain ⟨_,_,he'⟩ := ht' t rfl
  exact he.symm.trans he'

theorem exists_reads (hi : p ∈ I.W) (hk : p ∈ K.W) : ∃ d, I.Reads K p d := by
  obtain ⟨_,_,C,hC⟩ := resolved_crossingChart D
    (inter_mem (I.opened.mem_nhds hi) (K.opened.mem_nhds hk))
  let S := D.w.pt ⁻¹' C.patch
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    C.preimage_pathConnected.isConnected.isPreconnected
  have si : S ⊆ D.w.pt ⁻¹' I.W := fun _ ht ↦ (hC ht).1
  have sk : S ⊆ D.w.pt ⁻¹' K.W := fun _ ht ↦ (hC ht).2
  have hl := r.frameChange_locallyConstant (p := fun t : S ↦ (D.v ≫ π).pt t.val)
    (continuousOn_iff_continuous_domRestrict.mp (I.patch.cont.mono si))
    (continuousOn_iff_continuous_domRestrict.mp (K.patch.cont.mono sk))
    (fun t ↦ I.patch.covers (si t.property)) (fun t ↦ K.patch.covers (sk t.property))
  obtain ⟨t,ht⟩ := C.preimage_pathConnected.nonempty
  refine ⟨r.frameChange (I.lift (si ht)) (K.lift (sk ht)),?_⟩
  unfold Reads
  filter_upwards [C.open_patch.eventually_mem C.mem_patch] with z hz
  rintro u rfl
  exact ⟨si hz,sk hz,hl.apply_eq_of_preconnectedSpace ⟨u,hz⟩ ⟨t,ht⟩⟩

/-- The uniquely extended real change of frame. This is not a value of either
individual marking on the missing locus. -/
def realChange (hi : p ∈ I.W) (hk : p ∈ K.W) : N₀ ≃ₗ[ℝ] N₀ :=
  Classical.choose (I.exists_reads K hi hk)

theorem reads_realChange (hi : p ∈ I.W) (hk : p ∈ K.W) :
    I.Reads K p (I.realChange K hi hk) := Classical.choose_spec (I.exists_reads K hi hk)

theorem realChange_at {t : D.C.ratPt} (hi : D.w.pt t ∈ I.W) (hk : D.w.pt t ∈ K.W) :
    I.realChange K hi hk = r.frameChange (I.lift hi) (K.lift hk) := by
  have hd := I.reads_realChange K hi hk
  unfold Reads at hd
  obtain ⟨_,_,e⟩ := hd.self_of_nhds t rfl
  exact e.symm

theorem realChange_germ (hi : p ∈ I.W) (hk : p ∈ K.W) :
    ∀ᶠ z in 𝓝 p, ∀ (ui : z ∈ I.W) (uk : z ∈ K.W),
      I.realChange K ui uk = I.realChange K hi hk := by
  have hd := I.reads_realChange K hi hk
  unfold Reads at hd
  exact hd.eventually_nhds.mono fun _ hz ui uk ↦
    I.reads_unique K (I.reads_realChange K ui uk) hz

/-- Strict composition is inherited from real frames, not inferred from equality of flags. -/
theorem realChange_comp (hi : p ∈ I.W) (hk : p ∈ K.W) (ht : p ∈ T.W) :
    (I.realChange K hi hk).trans (K.realChange T hk ht) = I.realChange T hi ht := by
  apply I.reads_unique T _ (I.reads_realChange T hi ht)
  have hd := I.reads_realChange K hi hk
  have he := K.reads_realChange T hk ht
  unfold Reads at *
  filter_upwards [hd,he] with z hz hw
  intro t htz
  obtain ⟨ui,uk,e⟩ := hz t htz
  obtain ⟨_,ut,e'⟩ := hw t htz
  refine ⟨ui,ut,?_⟩
  rw [← e,← e',r.frameChange_comp]

/-- Complexification in the two independently chosen normed coordinates. -/
def change (hi : p ∈ I.W) (hk : p ∈ K.W) : E₀ ≃ₗ[ℂ] E₀ :=
  (I.coord.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀ (I.realChange K hi hk))).trans K.coord.symm

theorem change_germ (hi : p ∈ I.W) (hk : p ∈ K.W) :
    ∀ᶠ z in 𝓝 p, ∀ (ui : z ∈ I.W) (uk : z ∈ K.W), I.change K ui uk = I.change K hi hk := by
  filter_upwards [I.realChange_germ K hi hk] with z hz
  intro ui uk
  rw [change,change,hz ui uk]

theorem change_comp (hi : p ∈ I.W) (hk : p ∈ K.W) (ht : p ∈ T.W) :
    (I.change K hi hk).trans (K.change T hk ht) = I.change T hi ht := by
  unfold change
  rw [← I.realChange_comp K T hi hk ht,
    ← LinearEquiv.mul_eq_trans (K.realChange T hk ht) (I.realChange K hi hk),
    LinearEquiv.baseChange_mul,LinearEquiv.mul_eq_trans]
  apply LinearEquiv.ext
  intro v
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

/-- Each model uses its own starting frame; flatness compares its polarization to
that of the moving frame anywhere in the same original patch. -/
theorem pairing_at {t : D.C.ratPt} (ht : D.w.pt t ∈ I.W) :
    r.markedPairing b I.y = r.markedPairing b (I.patch.frame t) := by
  let S := D.w.pt ⁻¹' I.W
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp I.connected
  refine (congrArg (r.markedPairing b) I.patch.based.symm).trans ?_
  exact ((r.markedPairing_flat h).comp_continuous
    (continuousOn_iff_continuous_domRestrict.mp I.patch.cont)).apply_eq_of_preconnectedSpace
      ⟨I.x,I.hx⟩ ⟨t,ht⟩

/-- The reference period domain may depend on the marking. -/
abbrev model : Model E₀ := r.markedModel h I.coord I.y

theorem preserves_open {t : D.C.ratPt} (hi : D.w.pt t ∈ I.W) (hk : D.w.pt t ∈ K.W) :
    Carries (I.change K hi hk) (I.patch.flag (D.w.pt t)) (K.patch.flag (D.w.pt t)) ∧
      ∀ u v, K.model.h (I.change K hi hk u) (I.change K hi hk v) = I.model.h u v := by
  have hm := r.frameChange_matches h (I.lift hi) (K.lift hk)
  rw [change,I.realChange_at K hi hk]
  constructor
  · intro j v
    rw [K.patch.filtration _ hk,I.patch.filtration _ hi]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact hm.step j (I.coord v)
  · intro u v
    rw [model,model,r.markedModel_form,r.markedModel_form,I.pairing_at hi,K.pairing_at hk]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hm.pair (I.coord u) (I.coord v)

/-- At a point not on the original sheet, compare the two *extended* filtrations.
On a small chart the projection identities have a fixed conjugating map; they extend by
continuity on a dense set. No continuation of an individual flat frame is used. -/
theorem preserves (hi : p ∈ I.W) (hk : p ∈ K.W) :
    Carries (I.change K hi hk) (I.patch.flag p) (K.patch.flag p) ∧
      ∀ u v, K.model.h (I.change K hi hk u) (I.change K hi hk v) = I.model.h u v := by
  let e := I.change K hi hk
  have hh := ((I.opened.eventually_mem hi).and (K.opened.eventually_mem hk)).and
    (I.change_germ K hi hk)
  obtain ⟨_,_,C,hC⟩ := resolved_crossingChart D (p := p) (N := {z | (z ∈ I.W ∧ z ∈ K.W) ∧
    ∀ (ui : z ∈ I.W) (uk : z ∈ K.W), I.change K ui uk = e}) hh
  have hd (z) (hz : z ∈ C.patch ∩ Set.range D.w.pt) :
      Carries e (I.patch.flag z) (K.patch.flag z) ∧
        ∀ u v, K.model.h (e u) (e v) = I.model.h u v := by
    obtain ⟨hw,t,rfl⟩ := hz
    obtain ⟨⟨ui,uk⟩,he⟩ := hC hw
    rw [← he ui uk]
    exact I.preserves_open K ui uk
  obtain ⟨t,ht⟩ := C.preimage_pathConnected.nonempty
  refine ⟨?_,(hd _ ⟨ht,t,rfl⟩).2⟩
  have ci := I.patch.hol.continuousOn.mono (show C.patch ⊆ I.W from fun _ hz ↦ (hC hz).1.1)
  have ck := K.patch.hol.continuousOn.mono (show C.patch ⊆ K.W from fun _ hz ↦ (hC hz).1.2)
  intro j v
  have eq : Set.EqOn (fun z ↦ (K.patch.flag z).P j (e v)) (fun z ↦ e ((I.patch.flag z).P j v))
      (C.patch ∩ Set.range D.w.pt) := fun z hz ↦ (hd z hz).1.projection (hd z hz).2 j v
  have key : (K.patch.flag p).P j (e v) = e ((I.patch.flag p).P j v) :=
    eq.of_subset_closure (((Flag.continuous_P j).comp_continuousOn ck).clm_apply
      continuousOn_const) (e.toContinuousLinearEquiv.continuous.comp_continuousOn
        (((Flag.continuous_P j).comp_continuousOn ci).clm_apply continuousOn_const))
      Set.inter_subset_left C.patch_dense C.mem_patch
  constructor
  · intro hv
    have hfix := e.injective (key.symm.trans ((K.patch.flag p).P_eq hv))
    exact hfix ▸ (I.patch.flag p).P_mem j v
  · intro hv
    rw [(I.patch.flag p).P_eq hv] at key
    exact key ▸ (K.patch.flag p).P_mem j (e v)

/-! ### Actual minors and determinant transition functions on resolved overlaps -/

abbrev baseFlag : Flag I.model := I.patch.flag I.center

theorem ranks (hi : p ∈ I.domain) (hk : p ∈ K.domain) : SameStepRanks I.baseFlag K.baseFlag :=
  (I.preserves K hi.1 hk.1).1.centerRanks (I.in_graph hi) (K.in_graph hk)

/-- A determinant transition for a chosen set of steps. Values outside the overlap
are padding only, so holomorphy is asserted on the intersection. -/
def detProduct (s : Finset ℤ) (p : D.Z.ratPt) : ℂ := by
  classical
  exact if hp : p ∈ I.domain ∩ K.domain then
    ∏ j ∈ s, (markedChange (I.change K hp.1.1 hp.2.1) (I.ranks K hp.1 hp.2) (I.patch.flag p) j).det
    else 1

theorem detProduct_eq (s : Finset ℤ) (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.detProduct K s p =
      ∏ j ∈ s, (markedChange (I.change K hi.1 hk.1) (I.ranks K hi hk) (I.patch.flag p) j).det := by
  rw [detProduct,dite_eq_left (show p ∈ I.domain ∩ K.domain from ⟨hi,hk⟩)]

theorem detProduct_ne (s : Finset ℤ) (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.detProduct K s p ≠ 0 := by
  rw [I.detProduct_eq K s hi hk]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ markedChange_det_ne _
    (I.preserves K hi.1 hk.1).1 (I.in_graph hi) (K.in_graph hk) j

theorem detProduct_comp (s : Finset ℤ) (hi : p ∈ I.domain) (hk : p ∈ K.domain)
    (ht : p ∈ T.domain) :
    I.detProduct K s p * K.detProduct T s p = I.detProduct T s p := by
  rw [I.detProduct_eq K s hi hk,K.detProduct_eq T s hk ht,I.detProduct_eq T s hi ht,
    ← Finset.prod_mul_distrib,← I.change_comp K T hi.1 hk.1 ht.1]
  exact Finset.prod_congr rfl fun j _ ↦ markedChange_det_cocycle _ _ _
    (I.preserves K hi.1 hk.1).1 (K.preserves T hk.1 ht.1).1
    (I.in_graph hi) (K.in_graph hk) (T.in_graph ht) j

theorem detProduct_self (s : Finset ℤ) (hi : p ∈ I.domain) : I.detProduct I s p = 1 :=
  mul_left_cancel₀ (I.detProduct_ne I s hi hi)
    ((I.detProduct_comp I I s hi hi hi).trans (mul_one _).symm)

theorem detProduct_reverse (s : Finset ℤ) (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.detProduct K s p * K.detProduct I s p = 1 :=
  (I.detProduct_comp K I s hi hk hi).trans (I.detProduct_self s hi)

/-- On the full resolved overlap, every entry needed for the determinant is holomorphic:
the moving frame contributes a graph matrix, and the change of marking is constant as a germ. -/
theorem hol_detProduct {s : Finset ℤ} (hs : s ⊆ I.model.steps) :
    HolOn (I.detProduct K s) (I.domain ∩ K.domain) := by
  rintro p ⟨hi,hk⟩
  let e := I.change K hi.1 hk.1
  let f (j : ℤ) (z : D.Z.ratPt) := (markedChange e (I.ranks K hi hk) (I.patch.flag z) j).det
  have hh : HolAt (fun z ↦ ∏ j ∈ s, f j z) p := RegAt.prod (f := f) fun _ hj ↦
    (hol_markedChange_det e (I.ranks K hi hk) (I.in_graph hi) (hs hj)).comp (I.patch.hol hi.1)
  apply hh.congr
  filter_upwards [I.open_domain.eventually_mem hi,K.open_domain.eventually_mem hk,
    I.change_germ K hi.1 hk.1] with z ui uk he
  rw [I.detProduct_eq K s ui uk,he ui.1 uk.1]

theorem steps_eq : I.model.steps = Finset.Icc (0 : ℤ) (2 * width M) := rfl

/-- All steps, including repeated ones, for the Griffiths metric. -/
def factor : D.Z.ratPt → ℂ := I.detProduct K (Finset.Icc 0 (2 * width M))

theorem hol_factor : HolOn (I.factor K) (I.domain ∩ K.domain) :=
  I.hol_detProduct K I.steps_eq.ge

theorem factor_ne (hi : p ∈ I.domain) (hk : p ∈ K.domain) : I.factor K p ≠ 0 :=
  I.detProduct_ne K _ hi hk

theorem factor_comp (hi : p ∈ I.domain) (hk : p ∈ K.domain) (ht : p ∈ T.domain) :
    I.factor K p * K.factor T p = I.factor T p := I.detProduct_comp K T _ hi hk ht

def metric (p : D.Z.ratPt) : ℝ := pluckerMetric I.baseFlag (I.patch.flag p)

theorem metric_pos (hi : p ∈ I.domain) : 0 < I.metric p := pluckerMetric_pos (I.in_graph hi)

theorem metric_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.metric p = ‖I.factor K p‖ ^ 2 * K.metric p := by
  rw [factor,← I.steps_eq,I.detProduct_eq K _ hi hk]
  exact pluckerMetric_marked (I.ranks K hi hk) (I.steps_eq.trans K.steps_eq.symm) (I.preserves K hi.1 hk.1).1
    (I.preserves K hi.1 hk.1).2 (K.in_graph hk)

/-- The strict jumps agree even though the two flags have different polarization models. -/
theorem jumps_eq (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    jumps I.baseFlag = jumps K.baseFlag := by
  apply Finset.ext
  intro j
  simp only [jumps,Finset.mem_filter]
  have he := I.ranks K hi hk
  unfold SameStepRanks stepRank at he
  rw [he j,he (j - 1),I.steps_eq,K.steps_eq]

/-- Only proper positive jumps enter the `System.Index` evaluations. -/
def jumpFactor : D.Z.ratPt → ℂ := I.detProduct K (jumps I.baseFlag)

theorem hol_jumpFactor : HolOn (I.jumpFactor K) (I.domain ∩ K.domain) :=
  I.hol_detProduct K (Finset.filter_subset _ _)

theorem jumpFactor_ne (hi : p ∈ I.domain) (hk : p ∈ K.domain) : I.jumpFactor K p ≠ 0 :=
  I.detProduct_ne K _ hi hk

theorem jumpFactor_comp (hi : p ∈ I.domain) (hk : p ∈ K.domain) (ht : p ∈ T.domain) :
    I.jumpFactor K p * K.jumpFactor T p = I.jumpFactor T p := by
  unfold jumpFactor
  rw [← I.jumps_eq K hi hk]
  exact I.detProduct_comp K T _ hi hk ht

section Reindex

variable {M₁ M₂ M₃ : Model B} {U U' : Flag M₁} {W W' : Flag M₂} {Z : Flag M₃}
    (hr : SameStepRanks U W) (hj : jumps U = jumps W)

/-- The minor indices are reindexed by their actual filtration degree and step rank.
The two period domains may have different reference forms. -/
def degreeEquiv (hj : jumps U = jumps W) : ↥(jumps U) ≃ ↥(jumps W) where
  toFun q := ⟨q.val,(Finset.ext_iff.mp hj q.val).mp q.property⟩
  invFun q := ⟨q.val,(Finset.ext_iff.mp hj q.val).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def indicesEquiv (hr : SameStepRanks U W) (hj : jumps U = jumps W) (n : ℕ) :
    System.Index U n ≃ System.Index W n where
  toFun c q := c ((degreeEquiv hj).symm q) ∘ (finCongr (hr q.val)).symm
  invFun c q := c (degreeEquiv hj q) ∘ finCongr (hr q.val)
  left_inv c := by
    funext q i
    exact congrArg (c q) (Fin.ext rfl)
  right_inv c := by
    funext q i
    exact congrArg (c q) (Fin.ext rfl)

omit [FiniteDimensional ℂ B] in
theorem indicesEquiv_trans (hr' : SameStepRanks W Z) (hj' : jumps W = jumps Z)
    (hr'' : SameStepRanks U Z) (hj'' : jumps U = jumps Z) (n : ℕ) :
    (indicesEquiv hr hj n).trans (indicesEquiv hr' hj' n) = indicesEquiv hr'' hj'' n := by
  apply Equiv.ext
  intro c
  funext q i
  exact congrArg (c ((degreeEquiv hj'').symm q)) (Fin.ext rfl)

theorem coordinate_transport {e : B ≃ₗ[ℂ] B} (he : Carries e U' W') (hw : W' ∈ W.hood)
    (d : Basis (Fin n) ℂ B) (c : System.Index U n) :
    graphCoordinate d U U' c = (∏ j ∈ jumps U, (markedChange e hr U' j).det) *
      graphCoordinate (d.map e) W W' (indicesEquiv hr hj n c) := by
  unfold graphCoordinate
  rw [← Finset.prod_coe_sort (jumps U),← Equiv.prod_comp (degreeEquiv hj)
    (fun q ↦ minor (d.map e) (graphFrame W W' q.val) (indicesEquiv hr hj n c q)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ minor_marked_change d hr he hw q.val (c q)

end Reindex

def reindex (hi : p ∈ I.domain) (hk : p ∈ K.domain) (n : ℕ) :
    System.Index I.baseFlag n ≃ System.Index K.baseFlag n :=
  indicesEquiv (I.ranks K hi hk) (I.jumps_eq K hi hk) n

theorem reindex_comp (hi : p ∈ I.domain) (hk : p ∈ K.domain) (ht : p ∈ T.domain) (n : ℕ) :
    (I.reindex K hi hk n).trans (K.reindex T hk ht n) = I.reindex T hi ht n :=
  indicesEquiv_trans (I.ranks K hi hk) (I.jumps_eq K hi hk) (K.ranks T hk ht)
    (K.jumps_eq T hk ht) (I.ranks T hi ht) (I.jumps_eq T hi ht) n

/-- The transported basis is essential: the statement is not descent of the individual
fixed-coordinate minors to scalar functions or to global algebraic sections. -/
theorem coordinate_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) (d : Basis (Fin n) ℂ E₀)
    (c : System.Index I.baseFlag n) :
    graphCoordinate d I.baseFlag (I.patch.flag p) c = I.jumpFactor K p *
      graphCoordinate (d.map (I.change K hi.1 hk.1)) K.baseFlag (K.patch.flag p)
        (I.reindex K hi hk n c) := by
  rw [jumpFactor,I.detProduct_eq K _ hi hk]
  exact coordinate_transport (I.ranks K hi hk) (I.jumps_eq K hi hk)
    (I.preserves K hi.1 hk.1).1 (K.in_graph hk) d c

/-- The local evaluations agree in transported coordinates. No pivot nonvanishing
hypothesis is needed for this equality of total divisions. -/
theorem ratio_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) (d : Basis (Fin n) ℂ E₀)
    (c c' : System.Index I.baseFlag n) :
    graphCoordinate d I.baseFlag (I.patch.flag p) c /
      graphCoordinate d I.baseFlag (I.patch.flag p) c' =
    graphCoordinate (d.map (I.change K hi.1 hk.1)) K.baseFlag (K.patch.flag p)
        (I.reindex K hi hk n c) /
      graphCoordinate (d.map (I.change K hi.1 hk.1)) K.baseFlag (K.patch.flag p)
        (I.reindex K hi hk n c') := by
  rw [I.coordinate_glue K hi hk d c,I.coordinate_glue K hi hk d c',
    mul_div_mul_left _ _ (I.jumpFactor_ne K hi hk)]

/-! ### What the resolved local Plücker measurements detect -/

open ImmersedPolarized ImmersedMetric Q478.Twelve.PolarizedDifferential

/-- Only used on the graph domain. The flag belongs to the effective, marked
centralizer. There is no choice of a lift of the original period map at a crossing. -/
def levi (p : D.Z.ratPt) : Tg p →ₗ⋆[ℂ] Module.Dual ℂ (Tg p) := intrinsic I.patch.flag p

/-- The two pointwise forms agree even on the omitted branches. The isometry
of the reference domains is constant on a germ, not just at its centre. -/
theorem levi_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) : I.levi p = K.levi p := by
  have := D.smooth
  have := D.integral
  refine intrinsic_marked (U := I.W ∩ K.W) ⟨hi.1,hk.1⟩ (D.Z.π.hasDim_an p)
    (I.patch.hol hi.1) (K.patch.hol hk.1)
    (fun c y hy hm ↦ I.patch.horizontal c y hy hm.1)
    (fun c y hy hm ↦ K.patch.horizontal c y hy hm.2) (I.preserves K hi.1 hk.1).2 ?_
  filter_upwards [I.opened.eventually_mem hi.1,K.opened.eventually_mem hk.1,
    I.change_germ K hi.1 hk.1] with z ui uk he
  rw [← he ui uk]
  exact (I.preserves K ui uk).1

theorem levi_semipositive (p : D.Z.ratPt) :
    (I.levi p).IsSymm ∧ ∀ u : Tg p, 0 ≤ (I.levi p u u).re ∧
      ((I.levi p u u).re = 0 ↔ u ∈ LinearMap.ker (differential I.patch.flag p)) := by
  rw [← intrinsic_ker]
  exact intrinsic_semipositive _ _

/-- A single nonvanishing pivot suffices. The test needs only single-column
exchanges, including where the extended differential has a kernel. -/
theorem levi_zero_iff_exchange {l : ℕ} (c : Analytic.Chart D.Z.ratPt (Cn n))
    {y : Cn n} (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain)
    (β : Basis (Fin l) ℂ E₀) {a : System.Index I.baseFlag l}
    (ha : graphCoordinate β I.baseFlag (I.patch.flag (c.symm y)) a ≠ 0) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    (I.levi (c.symm y) d d).re = 0 ↔ ∀ s : Exchange a,
      fderiv ℂ (fun t ↦ graphCoordinate β I.baseFlag (I.patch.flag (c.symm t)) s.index /
        graphCoordinate β I.baseFlag (I.patch.flag (c.symm t)) a) y v = 0 := by
  have hh := I.patch.horizontal c y hy hi.1
  dsimp only
  rw [((I.levi_semipositive _).2 _).2, LinearMap.mem_ker,
    differential_chart hy (I.patch.hol hi.1) hh, ← LinearMap.mem_ker,
    lowering_ker (F := I.patch.flag ∘ c.symm) hh]
  exact invisible_iff_exchange (F := I.patch.flag ∘ c.symm)
    ((I.patch.hol hi.1).comp (c.symm_regAt hy)) (I.in_graph hi) ha v

/-- The measured form is the actual four-point Levi limit of the full
filtration weight in this fixed graph frame, not a norm of the jump tuple. -/
theorem metric_levi_limit (c : Analytic.Chart D.Z.ratPt (Cn n))
    {y : Cn n} (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    Tendsto (leviQuotient (fun t : ℂ ↦ -Real.log (I.metric (c.symm (y + t • v)))))
      (𝓝[≠] 0) (𝓝 (I.levi (c.symm y) d d).re) := by
  have hh := I.patch.horizontal c y hy hi.1
  dsimp only
  rw [levi, intrinsic_chart hy (I.patch.hol hi.1) hh]
  have hd : Tendsto (fun t : ℂ ↦ y + t • v) (𝓝 0) (𝓝 y) := by
    have ht : Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [zero_smul,add_zero] using (ht.smul_const v).const_add y
  have he := ((c.symm_regAt hy).continuousAt.tendsto.comp hd).eventually
    (I.open_domain.eventually_mem hi)
  apply (graphPotential_levi_limit (F := I.patch.flag ∘ c.symm) hh (I.in_graph hi) v).congr'
  apply GriffithsPatch.leviQuotient_of_add_const (r := Real.log (I.metric I.center))
  filter_upwards [he] with t ht
  exact graphPotential_eq_log_metric (I.in_graph ht)

/-- Openness uses local injectivity only near a regular point. In particular
it does not require isolated fibres all along the omitted divisors. -/
theorem open_regular : IsOpen {p ∈ I.domain | Regular (I.levi p)} := by
  have := D.smooth
  have := D.integral
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hi,hr⟩
  have inj := (intrinsic_regular_iff I.patch.flag p).mp hr
  have him := HolImmersionAt.of_injective_dHol_of_hasDim (D.Z.π.hasDim_an p)
    (I.patch.hol hi.1) (fun _ _ e ↦ inj (congrArg (graded (I.patch.flag p)) e))
  obtain ⟨S,hs,hs'⟩ := him.injOn
  obtain ⟨U,sub,ho,hp⟩ := mem_nhds_iff.mp (inter_mem (I.open_domain.mem_nhds hi) hs)
  have hh : ChartHorizontal U I.patch.flag := fun c y hy hu ↦
    I.patch.horizontal c y hy (sub hu).1.1
  have iso (x) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, I.patch.flag y = I.patch.flag x → y = x := by
    filter_upwards [ho.eventually_mem hx] with y hy
    exact hs' (sub hy).2 (sub hx).2
  have op := (differential_open_dense ho (fun x _ ↦ ⟨_,D.Z.π.hasDim_an x⟩)
    (fun _ hx ↦ I.patch.hol (sub hx).1.1) hh iso).1
  filter_upwards [op.eventually_mem ⟨hp,inj⟩] with y hy
  exact ⟨(sub hy.1).1,(intrinsic_regular_iff _ _).mpr hy.2⟩

/-- Compare with any continuous marked sheet on a further quotient window.
The two moving flags need not take values in the same vector space. The
isometry on the comparison germ is obtained from the actual flat frames. -/
theorem intrinsic_flat {E : P.Shrink} (S : F.FlatSheet E r) {t : D.C.ratPt}
    {g : D.C.ratPt → E.patch.O.ratPt} (hi : D.w.pt t ∈ I.W) (hs : g t ∈ S.D.c.target)
    (hg : HolAt g t) (he : ∀ᶠ u in 𝓝 t, E.j.pt (g u) = (D.v ≫ π).pt u) :
    intrinsic (I.patch.flag ∘ D.w.pt) t = intrinsic (S.D.flags h ∘ g) t := by
  have := D.smooth
  have := D.irr
  have := D.inc
  have : Smooth D.C.π := by rw [← D.w.over]; infer_instance
  have hw := (D.w.holIsoAt_pt t).holAt.continuousAt.eventually (I.opened.eventually_mem hi)
  have ht := hg.continuousAt.eventually (S.D.c.open_target.eventually_mem hs)
  obtain ⟨U,sub,ho,hu⟩ := mem_nhds_iff.mp (hw.and (ht.and (hg.eventually.and he)))
  have hm : Set.MapsTo D.w.pt U I.W := fun _ hx ↦ (sub hx).1
  have hn : Set.MapsTo g U S.D.c.target := fun _ hx ↦ (sub hx).2.1
  have hgu : HolOn g U := fun _ hx ↦ (sub hx).2.2.1
  let z (x : U) : S.D.c.target := ⟨g x.val,hn x.property⟩
  have cz : Continuous z := (continuousOn_iff_continuous_domRestrict.mp
    hgu.continuousOn).subtype_mk _
  let i (x : U) := I.lift (hm x.property)
  let k (x : U) : r.v ⁻¹' {(D.v ≫ π).pt x.val} :=
    ⟨S.σ (z x),(S.sec (z x)).trans (sub x.property).2.2.2⟩
  let d (x : U) := r.frameChange (i x) (k x)
  have hd : IsLocallyConstant d := r.frameChange_locallyConstant
    (p := fun x : U ↦ (D.v ≫ π).pt x.val)
    (continuousOn_iff_continuous_domRestrict.mp (I.patch.cont.mono hm)) (S.cont.comp cz)
    (fun x ↦ (i x).property) (fun x ↦ (k x).property)
  let o : U := ⟨t,hu⟩
  let a := identify S.D.i F.C b (S.Z (z o))
  let e (l : N₀ ≃ₗ[ℝ] N₀) := (I.coord.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀ l)).trans a.symm
  have carry (x : U) : Carries (e (d x)) (I.patch.flag (D.w.pt x.val))
      (S.D.flags h (z x).val) := by
    intro p v
    rw [I.patch.filtration _ (hm x.property),(S.effective_at h (z o) (z x)).1 p]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,e,a,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact (r.frameChange_matches h (i x) (k x)).step p (I.coord v)
  have hor : ChartHorizontal S.D.c.target (S.D.flags h) := by
    intro n c y hy hx
    exact ((S.D.variation h c).lifts y ⟨hy,hx⟩).self_of_nhds.2.1
  refine intrinsic_marked (e := e (d o)) hu (D.C.π.hasDim_an t)
    ((I.patch.hol hi).comp (D.w.regAt_pt _)) ((S.D.hol_flags h hs).comp hg)
    (ChartHorizontal.comp I.patch.horizontal I.opened I.patch.hol
      (fun _ _ ↦ D.w.regAt_pt _) hm)
    (ChartHorizontal.comp hor S.D.c.open_target (fun _ hx ↦ S.D.hol_flags h hx) hgu hn) ?_ ?_
  · intro u v
    rw [(S.effective_at h (z o) (z o)).2,r.markedModel_form,I.pairing_at hi]
    simp only [e,a,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact (r.frameChange_matches h (i o) (k o)).pair (I.coord u) (I.coord v)
  · rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨t,hu⟩ : U), eventually_map]
    filter_upwards [hd.eventually_eq o] with x hx
    rw [← hx]
    exact carry x

/-- Strict positivity on the base sheet passes through the actual étale
projection and the open immersion, without identifying tangent spaces by fiat. -/
theorem regular_of_flat {E : P.Shrink} (S : F.FlatSheet E r) {t : D.C.ratPt}
    {g : D.C.ratPt → E.patch.O.ratPt} (hi : D.w.pt t ∈ I.W) (hs : g t ∈ S.D.c.target)
    (hg : HolIsoAt g t) (he : ∀ᶠ u in 𝓝 t, E.j.pt (g u) = (D.v ≫ π).pt u)
    (hinj : Function.Injective (differential (S.D.flags h) (g t))) :
    Regular (I.levi (D.w.pt t)) := by
  have := D.inc
  have reg : Regular (intrinsic (S.D.flags h ∘ g) t) := by
    rw [intrinsic_regular_iff,differential_comp (S.D.hol_flags h hs) hg.holAt]
    exact hinj.comp hg.bijective_dHol.1
  rw [← I.intrinsic_flat S hi hs hg.holAt he,intrinsic_regular_iff,
    differential_comp (I.patch.hol hi) (D.w.regAt_pt _)] at reg
  apply (intrinsic_regular_iff _ _).mpr
  exact (Function.Injective.of_comp_iff' _ (D.w.holIsoAt_pt t).bijective_dHol).mp reg

/-- Density is tested inside this particular chart. We only ask for a flat
sheet in the image of a nonempty open, not for surjectivity of the component. -/
theorem dense_regular : I.domain ⊆ closure {p ∈ I.domain | Regular (I.levi p)} := by
  have := D.et
  let E : P.Shrink := ⟨P,𝟙 _,𝟙 _,denseRange_id,denseRange_id,
    IsPullback.id_horiz P.g.hom,(Category.id_comp _).symm⟩
  intro p hp
  apply _root_.mem_closure_iff.mpr
  intro U ho hu
  let V := D.w.pt ⁻¹' (U ∩ I.domain)
  have hv : IsOpen V := (ho.inter I.open_domain).preimage (D.w.continuous_pt _)
  obtain ⟨u,hu⟩ := meets (D := D) ((ho.inter I.open_domain).eventually_mem ⟨hu,hp⟩)
  have op : IsOpen ((D.v ≫ π).pt '' V) :=
    (HolIsoAt.isLocalHomeomorph (D.v ≫ π).holIsoAt_pt).isOpenMap _ hv
  obtain ⟨S,sub⟩ := F.exists_flat_sheet E r op ⟨_,u,hu,rfl⟩
  obtain ⟨z,hz,_,_,_,hinj⟩ := S.exists_immersive h
  obtain ⟨t,ht,rfl⟩ := sub hz
  refine ⟨D.w.pt t,ht.1,ht.2,I.regular_of_flat S (g := (D.v ≫ π).pt) ht.2.1 hz
    ((D.v ≫ π).holIsoAt_pt t) ?_ hinj⟩
  exact Eventually.of_forall fun _ ↦ SFT.pt_id _

/-- One fixed pivot and actual normalized bases at the chart centre, including
when the centre lies on omitted branches. On an open dense subset of this same
neighbourhood every nonzero tangent direction is detected by the derivative of
one of the *evaluated* exchange minors. No algebraic system is used. -/
theorem exists_detecting_pivot {l : ℕ} (β : Basis (Fin l) ℂ E₀) :
    ∃ (a : System.Index I.baseFlag l) (U R : Set D.Z.ratPt),
      IsOpen U ∧ I.center ∈ U ∧ U ⊆ I.domain ∧
      (∀ p ∈ U, LocalPivot I.patch.flag I.center β a p) ∧
      IsOpen R ∧ R ⊆ U ∧ U ⊆ closure R ∧
      ∀ {n : ℕ} (c : Analytic.Chart D.Z.ratPt (Cn n)) (y : Cn n), y ∈ c.target →
        c.symm y ∈ R → ∀ v : Cn n, v ≠ 0 → ∃ s : Exchange a,
          fderiv ℂ (fun z ↦ frameProduct β (pivotFrame β a (I.patch.flag (c.symm z)))
            s.index) y v ≠ 0 := by
  obtain ⟨a,ha⟩ := I.patch.exists_pivot I.opened I.mem β
  obtain ⟨U,sub,ho,hu⟩ := mem_nhds_iff.mp (ha.and (I.open_domain.eventually_mem I.mem_domain))
  let R := U ∩ {p ∈ I.domain | Regular (I.levi p)}
  refine ⟨a,U,R,ho,hu,fun _ hx ↦ (sub hx).2,fun _ hx ↦ (sub hx).1,ho.inter I.open_regular,
    Set.inter_subset_left,fun _ hx ↦ ho.inter_closure ⟨hx,I.dense_regular (sub hx).2⟩,?_⟩
  intro n c y hy hr v hv
  let d := dHol c.symm y ((tgModel y).symm v)
  have hd : d ≠ 0 := by
    have he := (c.symm.holIsoAt hy).bijective_dHol.1.comp (tgModel y).symm.injective
    exact fun e ↦ hv (he (by simpa only [Function.comp_apply,map_zero] using e))
  have pos := hr.2.2.pos d hd
  by_contra! hn
  apply pos.ne'
  apply (I.levi_zero_iff_exchange c hy hr.2.1 β (a := a) (sub hr.1).1.2.1 v).mpr
  intro s
  have eq : (fun z ↦ frameProduct β (pivotFrame β a (I.patch.flag (c.symm z))) s.index) =ᶠ[𝓝 y]
      (fun z ↦ graphCoordinate β I.baseFlag (I.patch.flag (c.symm z)) s.index /
        graphCoordinate β I.baseFlag (I.patch.flag (c.symm z)) a) := by
    filter_upwards [(c.symm_regAt hy).continuousAt.eventually (ho.eventually_mem hr.1)]
      with z hz
    exact ((sub hz).1.2.2.2 s.index).1
  rw [← eq.fderiv_eq]
  exact hn s

end ResolvedPluckerChart

end SelectedFrame.Restriction


/-! ### From four values to the smooth curvature of the actual metric

On a complex line the central differences along the real and imaginary axes
recover the two real Hessians. We then use the antilinear projection of the
real derivative, with the normalization `i / (2π)`, to compute the curvature
on `(v, i v)`. The resulting formula is in ordinary scalar derivatives, so it
can be used under exterior evaluation on an arbitrary holomorphic plot.
-/

namespace Higgs.Plucker
open scoped ComplexConjugate ContDiff

section SmoothWeight
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M}

/-- Smoothness of an entry follows by expanding only the left argument
of the Hermitian pairing. In particular no holomorphy of the metric is used. -/
theorem smooth_graphGram_entry (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps)
    (i j : Fin (stepRank B p)) : SmoothAt (fun R ↦ graphGram B R p i j) Q := by
  let b := finBasis ℂ V
  have eq (R : Flag M) : graphGram B R p i j = ∑ k, conj (b.coord k (graphFrame B R p i)) *
      M.h (b k) (graphFrame B R p j) := by
    change M.h (graphFrame B R p i) (graphFrame B R p j) = _
    conv_lhs => lhs; arg 2; rw [← b.sum_repr (graphFrame B R p i)]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Basis.coord_apply]
  simp_rw [eq]
  apply RegAt.sum
  intro k _
  exact (hol_graph_entry h hp i (b.coord k)).smoothAt.conj.mul
    (hol_graph_entry h hp j (M.h (b k))).smoothAt

theorem smooth_graphGram_det (h : Q ∈ B.hood) {p : ℤ} (hp : p ∈ M.steps) :
    SmoothAt (fun R ↦ (graphGram B R p).det) Q := by
  simp only [Matrix.det_apply']
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  exact fun k _ ↦ smooth_graphGram_entry h hp (σ k) k

theorem smooth_pluckerMetric (h : Q ∈ B.hood) : SmoothAt (pluckerMetric B) Q := by
  let g := fun R ↦ ∏ p ∈ M.steps, (graphGram B R p).det
  have hg : SmoothAt g Q := RegAt.prod fun _ hp ↦ smooth_graphGram_det h hp
  have hn : g Q ≠ 0 := norm_pos_iff.mp (pluckerMetric_pos h)
  have hr : SmoothAt (fun z : ℂ ↦ ‖z‖) (g Q) := by
    apply smoothAt_iff.mpr
    filter_upwards [eventually_ne_nhds hn] with z hz
    exact contDiffAt_id.norm ℂ hz
  exact hr.comp hg

theorem smooth_pluckerWeight (h : Q ∈ B.hood) :
    SmoothAt (fun R ↦ -Real.log (pluckerMetric B R)) Q := by
  have hl : SmoothAt Real.log (pluckerMetric B Q) :=
    smoothAt_iff.mpr ((eventually_ne_nhds (pluckerMetric_pos h).ne').mono
      fun _ hn ↦ Real.contDiffAt_log.mpr hn)
  exact (hl.comp (smooth_pluckerMetric h)).neg

end SmoothWeight

section CentralDifference
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E}

private theorem along_line (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

/-- The real second central difference with no remainder estimate assumed. -/
theorem centralDifference_limit (hf : ContDiffAt ℝ 2 f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) + f (x + (-t) • v) - 2 * f x) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (fderiv ℝ (fderiv ℝ f) x v v)) := by
  let g := fun t : ℝ ↦ f (x + t • v)
  let k := fun t : ℝ ↦ fderiv ℝ f (x + t • v) v
  let H := fderiv ℝ (fderiv ℝ f) x v v
  have hd : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt g (k t) t := by
    have ht := (along_line x v 0).continuousAt.tendsto
    simp only [zero_smul,add_zero] at ht
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (along_line x v t)
  have hk : HasDerivAt k H 0 := by
    have d := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have c := d.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
    have hx : x + (0 : ℝ) • v = x := by simp
    have c' := c
    rw [← hx] at c'
    simpa only [hx, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      using! c'.comp_hasDerivAt 0 (along_line x v 0)
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).neg
  have hnum : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ g s + g (-s) - 2 * f x) (k t - k (-t)) t := by
    filter_upwards [hd,hneg.eventually hd] with t hp hm
    simpa only [Function.comp_def, mul_neg, mul_one, sub_eq_add_neg] using!
      (hp.add (hm.comp t (hasDerivAt_id' t).neg)).sub_const (2 * f x)
  have hden (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have hk' : HasDerivAt (fun t ↦ k t - k (-t)) (H + H) 0 := by
    have hn := hk
    rw [← neg_zero (G := ℝ)] at hn
    simpa only [Function.comp_def, mul_neg, mul_one, sub_neg_eq_add] using!
      hk.sub (hn.comp 0 (hasDerivAt_id' (0 : ℝ)).neg)
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t ↦ k t - k (-t)) (g' := fun t ↦ 2 * t)
    (hnum.filter_mono nhdsWithin_le_nhds) (Eventually.of_forall hden)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht) ?_ ?_ ?_
  · have h := hnum.self_of_nhds.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa only [neg_zero, g, zero_smul, add_zero, two_mul, sub_self] using h
  · simpa using ((hden 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  · have h := hk'.tendsto_slope_zero.div_const 2
    rw [show (H + H) / 2 = H by ring] at h
    refine h.congr fun t ↦ ?_
    simp only [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul]
    ring

end CentralDifference

section ScalarCurvature
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E}

/-- Restrict the four-point limit to the real radius. Both axes still appear;
the linear terms cancel and the coefficient is a quarter of the trace. -/
theorem hessian_of_levi_limit (hf : ContDiffAt ℝ 2 f x) (v : E) {a : ℝ}
    (hl : Tendsto (leviQuotient (fun t : ℂ ↦ f (x + t • v))) (𝓝[≠] 0) (𝓝 a)) :
    (fderiv ℝ (fderiv ℝ f) x v v +
      fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)) / 4 = a := by
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
  have hd := ((centralDifference_limit hf v).add
    (centralDifference_limit hf (Complex.I • v))).div_const 4
  refine tendsto_nhds_unique (hd.congr ?_) (hl.comp ht)
  intro t
  simp only [Function.comp_apply, leviQuotient, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    zero_smul, add_zero, neg_smul, mul_smul, Complex.coe_smul, smul_comm Complex.I t]
  ring

/-- Exterior derivative of the antilinear part of `df`, evaluated on two
constant vectors. The scalar potential is complex-valued as for a degree-zero
form. Multiplication by `i/(2π)` is the first Chern form convention. -/
def chernEval (u : E → ℂ) (x v w : E) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    (fderiv ℝ (fun z ↦ Wirtinger.minus (fderiv ℝ u z) w) x v -
     fderiv ℝ (fun z ↦ Wirtinger.minus (fderiv ℝ u z) v) x w)

theorem chernEval_congr {u g : E → ℂ} (h : u =ᶠ[𝓝 x] g) (v w : E) :
    chernEval u x v w = chernEval g x v w := by
  have eq (b : E) : (fun z ↦ Wirtinger.minus (fderiv ℝ u z) b) =ᶠ[𝓝 x]
      fun z ↦ Wirtinger.minus (fderiv ℝ g z) b := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  rw [chernEval, chernEval, (eq w).fderiv_eq, (eq v).fderiv_eq]

private theorem deriv_minus_real (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun z ↦ Wirtinger.minus (fderiv ℝ (fun t ↦ (f t : ℂ)) z) w) x v =
      (2 : ℂ)⁻¹ * (↑(fderiv ℝ (fderiv ℝ f) x v w) + Complex.I *
        ↑(fderiv ℝ (fderiv ℝ f) x v (Complex.I • w))) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let k (b : E) := fun z ↦ (fderiv ℝ f z b : ℂ)
  have dk (b : E) : HasFDerivAt (k b) (Complex.ofRealCLM.comp (H.flip b)) x := by
    have d := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have c := d.clm_apply (hasFDerivAt_const b x (𝕜 := ℝ))
    rw [ContinuousLinearMap.comp_zero,zero_add] at c
    exact Complex.ofRealCLM.hasFDerivAt.comp x c
  have he : (fun z ↦ Wirtinger.minus (fderiv ℝ (fun t ↦ (f t : ℂ)) z) w) =ᶠ[𝓝 x]
      fun z ↦ (2 : ℂ)⁻¹ * (k w z + Complex.I * k (Complex.I • w) z) := by
    filter_upwards [hf.eventually (by simp)] with z hz
    have hz' := Complex.ofRealCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt
    change Wirtinger.minus (fderiv ℝ (Complex.ofRealCLM ∘ f) z) w = _
    rw [hz'.fderiv, Wirtinger.minus_apply]
    rfl
  have d := ((dk w).add ((dk (Complex.I • w)).const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹)
  simp only [Pi.add_apply] at d
  rw [he.fderiv_eq, d.fderiv]
  rfl

/-- The exact normalization and sign, not just equivalence of positivity tests. -/
theorem chernEval_of_levi_limit (hf : ContDiffAt ℝ 2 f x) (v : E) {a : ℝ}
    (hl : Tendsto (leviQuotient (fun t : ℂ ↦ f (x + t • v))) (𝓝[≠] 0) (𝓝 a)) :
    chernEval (fun z ↦ (f z : ℂ)) x v (Complex.I • v) = (↑(a / Real.pi) : ℂ) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [chernEval, deriv_minus_real hf, deriv_minus_real hf,
    ← hessian_of_levi_limit hf v hl, hs v (Complex.I • v), smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg]
  push_cast
  rw [show (Complex.I / (2 * Real.pi : ℂ)) = Complex.I * (2 * Real.pi : ℂ)⁻¹ by ring]
  generalize fderiv ℝ (fderiv ℝ f) x = H
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Polarization for the curvature of a real weight. The two Hessian arguments
are interchangeable, so the diagonal values on complex lines determine *all*
two-vector evaluations, not just their real parts. -/
theorem chernEval_polarize (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    let u := fun z ↦ (f z : ℂ)
    2 * chernEval u x v w = chernEval u x v (Complex.I • v) +
      chernEval u x w (Complex.I • w) -
      chernEval u x (v + Complex.I • w) (Complex.I • (v + Complex.I • w)) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  dsimp only
  simp only [chernEval, deriv_minus_real hf]
  simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, map_add, map_neg,
    add_apply, neg_apply,
    hs (Complex.I • v) v, hs (Complex.I • w) w, hs (Complex.I • w) v,
    hs (Complex.I • v) w, hs (Complex.I • w) (Complex.I • v), hs w v]
  push_cast
  ring

/-- The scaled `d̄` of a weight, in ordinary real differential forms. -/
def chernOne (u : E → ℂ) (z : E) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
    ((Complex.I / (2 * Real.pi : ℂ)) • Wirtinger.minus (fderiv ℝ u z))

/-- The actual local two-form. As with `fderiv`, its value outside the
smooth locus is irrelevant; all theorems specify the germ being used. -/
def chernTwo (u : E → ℂ) : E → E [⋀^Fin 2]→L[ℝ] ℂ := extDeriv (chernOne u)

theorem chernTwo_congr {u g : E → ℂ} (h : u =ᶠ[𝓝 x] g) : chernTwo u x = chernTwo g x := by
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [h.eventuallyEq_nhds] with z hz
  rw [chernOne, chernOne, hz.fderiv_eq]

variable [FiniteDimensional ℂ E] {u : E → ℂ}

private theorem smooth_minus (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun z ↦ Wirtinger.minus (fderiv ℝ u z)) x := by
  let L := ((Wirtinger.minus (E := E) (F := ℂ)).restrictScalars ℝ).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp x (hu.fderiv_right (by simp))

theorem smooth_chernOne (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (chernOne u) x := by
  let T := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  exact T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    ((smooth_minus hu).const_smul (Complex.I / (2 * Real.pi : ℂ)))

theorem smooth_chernTwo (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (chernTwo u) x := by
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := 1)).contDiff.contDiffAt.comp
    x ((smooth_chernOne hu).fderiv_right (m := ∞) (by simp))

theorem chernTwo_closed (hu : ContDiffAt ℝ ∞ u x) : extDeriv (chernTwo u) x = 0 :=
  extDeriv_extDeriv_apply (smooth_chernOne hu) (by simp)

theorem chernTwo_apply (hu : ContDiffAt ℝ ∞ u x) (v w : E) :
    chernTwo u x ![v,w] = chernEval u x v w := by
  let a := Complex.I / (2 * Real.pi : ℂ)
  let g (b : E) := fun z ↦ Wirtinger.minus (fderiv ℝ u z) b
  have h (b : E) : DifferentiableAt ℝ (g b) x :=
    ((smooth_minus hu).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [chernTwo, extDeriv_apply ((smooth_chernOne hu).differentiableAt (by simp)),
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change fderiv ℝ (fun z ↦ a * g w z) x v + -(fderiv ℝ (fun z ↦ a * g v z) x w) =
    a * (fderiv ℝ (g w) x v - fderiv ℝ (g v) x w)
  rw [((h w).hasFDerivAt.const_mul a).fderiv, ((h v).hasFDerivAt.const_mul a).fderiv]
  rw [mul_sub, sub_eq_add_neg]
  rfl

/-- Descent test in a common coordinate chart. It is enough to match the
measurements on individual complex lines for two real smooth weights. -/
theorem chernTwo_eq_of_diag {g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ v : E, chernEval (fun z ↦ (f z : ℂ)) x v (Complex.I • v) =
      chernEval (fun z ↦ (g z : ℂ)) x v (Complex.I • v)) :
    chernTwo (fun z ↦ (f z : ℂ)) x = chernTwo (fun z ↦ (g z : ℂ)) x := by
  ext a : 1
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha, chernTwo_apply (u := fun z ↦ (f z : ℂ)) (Complex.ofRealCLM.contDiff.contDiffAt.comp x hf),
    chernTwo_apply (u := fun z ↦ (g z : ℂ)) (Complex.ofRealCLM.contDiff.contDiffAt.comp x hg)]
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [chernEval_polarize (hf.of_le (by simp)), chernEval_polarize (hg.of_le (by simp))]
  simp only [he]

/-- Coordinate change by a holomorphic map, including maps of deficient rank.
The antilinear projection commutes with precomposition by its complex derivative. -/
theorem chernTwo_pullback {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {g : A → E} {t : A} (hu : ContDiffAt ℝ ∞ u (g t)) (hg : AnalyticAt ℂ g t) :
    chernTwo (u ∘ g) t = (chernTwo u (g t)).compContinuousLinearMap (fderiv ℝ g t) := by
  have d := (smooth_chernOne hu).differentiableAt (by simp)
  have h : ContDiffAt ℝ ∞ g t := hg.contDiffAt.restrict_scalars ℝ
  rw [chernTwo, chernTwo, ← extDeriv_pullback d h (by simp)]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [hg.eventually_analyticAt,
    hg.continuousAt.eventually ((hu.of_le (m := 1) (by simp)).eventually (by simp))]
    with z hz hz'
  have dg := hz.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have du := (hz'.differentiableAt one_ne_zero).hasFDerivAt
  ext v : 1
  change (Complex.I / (2 * Real.pi : ℂ)) * Wirtinger.minus (fderiv ℝ (u ∘ g) z) (v 0) =
    (Complex.I / (2 * Real.pi : ℂ)) * Wirtinger.minus (fderiv ℝ u (g z)) (fderiv ℝ g z (v 0))
  rw [(du.comp z dg).fderiv,dg.fderiv,Wirtinger.minus_apply,Wirtinger.minus_apply]
  have he (b : A) : (fderiv ℂ g z).restrictScalars ℝ b = fderiv ℂ g z b := rfl
  simp only [ContinuousLinearMap.comp_apply,he,map_smul]

end ScalarCurvature

end Higgs.Plucker

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

variable {Y A : SchFT ℂ} {j : P.O ⟶ Y}
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {p : D.Z.ratPt}

namespace ResolvedPluckerChart
open ImmersedPolarized ImmersedMetric Q478.Twelve.PolarizedDifferential
open scoped ContDiff
variable {r h D} (I K : r.ResolvedPluckerChart h D)

/-- On the actual graph neighbourhood the determinant metric and its real
weight are smooth. No frame or metric regularity hypotheses are added. -/
theorem smooth_metric (hi : p ∈ I.domain) : SmoothAt I.metric p :=
  (smooth_pluckerMetric (I.in_graph hi)).comp (I.patch.hol hi.1).smoothAt

theorem smooth_weight (hi : p ∈ I.domain) : SmoothAt (fun t ↦ -Real.log (I.metric t)) p :=
  (smooth_pluckerWeight (I.in_graph hi)).comp (I.patch.hol hi.1).smoothAt

variable (c : Analytic.Chart D.Z.ratPt (Cn n)) {y : Cn n}

/-- Inverse chart evaluation of the real negative logarithm of the squared length. -/
def weightIn (z : Cn n) : ℝ := -Real.log (I.metric (c.symm z))

theorem smooth_weightIn (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) :
    ContDiffAt ℝ ∞ (I.weightIn c) y :=
  (smoothAt_iff.mp ((I.smooth_weight hi).comp (c.symm_regAt hy).smoothAt)).self_of_nhds

/-- A genuine local alternating form in the supplied coordinates. It is used
only on the inverse image of the graph domain inside the chart target. -/
def curvature : Cn n → Cn n [⋀^Fin 2]→L[ℝ] ℂ := chernTwo (fun z ↦ (I.weightIn c z : ℂ))

theorem smooth_curvature (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) :
    ContDiffAt ℝ ∞ (I.curvature c) y :=
  smooth_chernTwo (Complex.ofRealCLM.contDiff.contDiffAt.comp y (I.smooth_weightIn c hy hi))

theorem curvature_closed (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) :
    extDeriv (I.curvature c) y = 0 :=
  chernTwo_closed (Complex.ofRealCLM.contDiff.contDiffAt.comp y (I.smooth_weightIn c hy hi))

/-- This is also the formula for any choice of smooth extension with this germ. -/
theorem chernEval_eq (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) {u : Cn n → ℂ}
    (hu : u =ᶠ[𝓝 y] fun z ↦ (I.weightIn c z : ℂ)) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    chernEval u y v (Complex.I • v) = (↑((I.levi (c.symm y) d d).re / Real.pi) : ℂ) := by
  rw [chernEval_congr hu]
  exact chernEval_of_levi_limit ((I.smooth_weightIn c hy hi).of_le (by simp)) v
    (I.metric_levi_limit c hy hi v)

theorem curvature_eval (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) (v : Cn n) :
    let d := dHol c.symm y ((tgModel y).symm v)
    I.curvature c y ![v,Complex.I • v] = (↑((I.levi (c.symm y) d d).re / Real.pi) : ℂ) := by
  dsimp only
  rw [curvature,chernTwo_apply (u := fun z ↦ (I.weightIn c z : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (I.smooth_weightIn c hy hi))]
  exact I.chernEval_eq c hy hi EventuallyEq.rfl v

/-- Marking and graph centre may both change. Polarization proves equality as
alternating maps, using the isometry germ of the actual two marked patches. -/
theorem curvature_glue (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain)
    (hk : c.symm y ∈ K.domain) : I.curvature c y = K.curvature c y := by
  refine chernTwo_eq_of_diag (I.smooth_weightIn c hy hi) (K.smooth_weightIn c hy hk) ?_
  intro v
  let d := dHol c.symm y ((tgModel y).symm v)
  have e := congrArg (fun H : Tg (c.symm y) →ₗ⋆[ℂ] Module.Dual ℂ (Tg (c.symm y)) ↦
    (↑((H d d).re / Real.pi) : ℂ)) (I.levi_glue K hi hk)
  exact (I.chernEval_eq c hy hi EventuallyEq.rfl v).trans
    (e.trans (K.chernEval_eq c hy hk EventuallyEq.rfl v).symm)

/-- Both the analytic coordinates and the graph marking may be changed in
one step. The right side uses the real derivative of the actual transition. -/
theorem curvature_change {k : ℕ} (e : Analytic.Chart D.Z.ratPt (Cn k))
    (hy : y ∈ c.target) (he : c.symm y ∈ e.source) (hi : c.symm y ∈ I.domain)
    (hk : c.symm y ∈ K.domain) : I.curvature c y =
      (K.curvature e (e (c.symm y))).compContinuousLinearMap (fderiv ℝ (e ∘ c.symm) y) := by
  let g := e ∘ c.symm
  have hg : AnalyticAt ℂ g y := ((e.regAt he).comp (c.symm_regAt hy)).analyticAt
  have hm : e.symm (g y) ∈ K.domain := by
    rw [show e.symm (g y) = c.symm y from e.left_inv he]
    exact hk
  have hu : ContDiffAt ℝ ∞ (fun t ↦ (K.weightIn e t : ℂ)) (g y) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (K.smooth_weightIn e (e.map_source he) hm)
  refine (I.curvature_glue K c hy hi hk).trans (Eq.trans ?_ (chernTwo_pullback hu hg))
  apply chernTwo_congr
  filter_upwards [(c.symm_regAt hy).continuousAt.eventually (e.eventually_left_inv he)] with z hz
  change (↑(-Real.log (K.metric (c.symm z))) : ℂ) = ↑(-Real.log (K.metric (e.symm (e (c.symm z)))))
  rw [hz]

theorem curvature_semipositive (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain) (v : Cn n) :
    0 ≤ (I.curvature c y ![v,Complex.I • v]).re := by
  rw [I.curvature_eval c hy hi v, Complex.ofReal_re]
  exact div_nonneg (((I.levi_semipositive _).2 _).1) Real.pi_pos.le

/-- Vanishing is tested using the actual derivatives of exchange minors in
any ambient basis with a nonzero pivot. No algebraic evaluation is assumed. -/
theorem curvature_zero_iff_exchange {l : ℕ} (hy : y ∈ c.target) (hi : c.symm y ∈ I.domain)
    (β : Basis (Fin l) ℂ (chartSpace G b F.A F.q F.i₀)) {a : System.Index I.baseFlag l}
    (ha : graphCoordinate β I.baseFlag (I.patch.flag (c.symm y)) a ≠ 0) (v : Cn n) :
    I.curvature c y ![v,Complex.I • v] = 0 ↔ ∀ s : Exchange a,
      fderiv ℂ (fun t ↦ graphCoordinate β I.baseFlag (I.patch.flag (c.symm t)) s.index /
        graphCoordinate β I.baseFlag (I.patch.flag (c.symm t)) a) y v = 0 := by
  rw [I.curvature_eval c hy hi v, Complex.ofReal_eq_zero, div_eq_zero_iff]
  exact (or_iff_left Real.pi_ne_zero).trans (I.levi_zero_iff_exchange c hy hi β ha v)

/-- A single open dense locus works for all analytic coordinates and all
nonzero directions simultaneously. The density is relative to the graph domain. -/
theorem curvature_positive_open_dense :
    ∃ U : Set D.Z.ratPt, IsOpen U ∧ U ⊆ I.domain ∧ I.domain ⊆ closure U ∧
      ∀ {k : ℕ} (e : Analytic.Chart D.Z.ratPt (Cn k)) {z : Cn k}, z ∈ e.target → e.symm z ∈ U →
        ∀ v : Cn k, v ≠ 0 → 0 < (I.curvature e z ![v,Complex.I • v]).re := by
  refine ⟨_,I.open_regular,fun _ hx ↦ hx.1,I.dense_regular,?_⟩
  intro k e z hz hu v hv
  have hd : dHol e.symm z ((tgModel z).symm v) ≠ 0 := by
    have hj := (e.symm.holIsoAt hz).bijective_dHol.1.comp (tgModel z).symm.injective
    exact fun h ↦ hv (hj (by simpa only [Function.comp_apply,map_zero] using h))
  rw [I.curvature_eval e hz hu.1 v, Complex.ofReal_re]
  exact div_pos (hu.2.pos _ hd) Real.pi_pos

end ResolvedPluckerChart

end SelectedFrame.Restriction

namespace Higgs.Plucker.VolumeBound

/-! ## Two-sided estimates for local determinant frames

The ambient polarization need not be positive on a filtration step. Its grade-sign
involution preserves the step, and identifies its polar dual with its Hodge dual.
This gives a lower bound as well as an upper bound for the length of an actual
basis wedge, without choosing a holomorphic orthonormal basis. -/

open scoped ComplexConjugate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B F : Flag M} {p : ℤ} {n : ℕ}

/-- The Hodge length in a marked fibre, with no weights. -/
def hlen (F : Flag M) (x : V) : ℝ := Real.sqrt (∑ i ∈ M.steps, F.mass i x)

private def parity (F : Flag M) (x : V) : V :=
  ∑ i ∈ M.steps, (sg i : ℂ) • F.Q i x

private theorem parity_mem {x : V} (hx : x ∈ F.fil p) : parity F x ∈ F.fil p := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rcases le_or_gt p i with h|h
  · exact F.pos.anti h (F.Q_mem i x).1
  · rw [Flag.Q,sub_apply,F.P_eq (F.pos.anti h.le hx),
      F.P_eq (F.pos.anti (show i + 1 ≤ p by omega) hx),sub_self]
    exact zero_mem _

private theorem parity_parity (F : Flag M) (x : V) : parity F (parity F x) = x := by
  have hq (i : ℤ) (hi : i ∈ M.steps) : F.Q i (parity F x) = (sg i : ℂ) • F.Q i x := by
    simp only [parity, map_sum, map_smul, fun j ↦ Q_on_grade F i (F.Q_mem j x)]
    simp [hi]
  refine Eq.trans ?_ (F.sum_Q x)
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq i hi, smul_smul, ← Complex.ofReal_mul, sg_mul_self, Complex.ofReal_one, one_smul]

private theorem h_parity (F : Flag M) (x y : V) : M.h x (parity F y) =
    ∑ i ∈ M.steps, (sg i : ℂ) * M.h (F.Q i x) (F.Q i y) := by
  simp only [parity,map_sum,map_smul,smul_eq_mul,fun i ↦ F.h_Q' x (F.Q_mem i y)]

private theorem h_parity_re (F : Flag M) (x : V) :
    (M.h x (parity F x)).re = ∑ i ∈ M.steps, F.mass i x := by
  simp [h_parity,Complex.re_sum,Flag.mass_Q]

private theorem parity_len (F : Flag M) (x : V) : hlen F (parity F x) = hlen F x := by
  rw [hlen,hlen,← h_parity_re,← h_parity_re,parity_parity,← M.symm.eq x (parity F x)]
  simp

private theorem core_bound {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : PreInnerProductSpace.Core ℂ E) (x y : E) :
    ‖c.inner x y‖ ≤ Real.sqrt (c.inner x x).re * Real.sqrt (c.inner y y).re :=
  InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℂ) (c := c) x y

/-- Cauchy-Schwarz for the possibly indefinite polarization, measured in the
positive metric of the given flag rather than the background norm on `V`. -/
theorem polarization_le (F : Flag M) (x y : V) : ‖M.h x y‖ ≤ hlen F x * hlen F y := by
  let c : PreInnerProductSpace.Core ℂ V := {
    inner := fun u v ↦ M.h u (parity F v)
    conj_inner_symm := fun u v ↦ by simp [h_parity,map_sum,M.symm.eq]
    re_inner_nonneg := fun u ↦ by
      change 0 ≤ (M.h u (parity F u)).re
      rw [h_parity_re]
      exact Finset.sum_nonneg (fun _ _ ↦ F.mass_nonneg _ _)
    add_left := fun u v w ↦ by simp
    smul_left := fun u v r ↦ by simp [map_smulₛₗ] }
  have hc := core_bound c x (parity F y)
  change ‖M.h x (parity F (parity F y))‖ ≤ Real.sqrt (M.h x (parity F x)).re *
    Real.sqrt (M.h (parity F y) (parity F (parity F y))).re at hc
  rw [h_parity_re,h_parity_re,parity_parity] at hc
  exact hc.trans_eq (congrArg (hlen F x * ·) (parity_len F y))

private theorem det_bound (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ K ^ 2) : ‖A.det‖ ≤ (n.factorial : ℝ) * (K ^ 2) ^ n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have he (σ : Equiv.Perm (Fin n)) : ‖((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  simp only [norm_mul, he, one_mul, norm_prod]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, K ^ 2 := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ ha (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

/-- Gram matrix of an arbitrary basis of an actual step. -/
def gram (b : Basis (Fin n) ℂ (F.fil p)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ M.h (b i) (b j)

omit [FiniteDimensional ℂ V] in
private theorem gram_apply (b : Basis (Fin n) ℂ (F.fil p)) (c : Fin n → ℂ) (i : Fin n) :
    (gram b).mulVec c i = M.h (b i) (b.equivFun.symm c) := by
  rw [b.equivFun_symm_apply]
  change (∑ j, M.h (b i) (b j) * c j) = _
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℂ V] in
theorem gram_unit (b : Basis (Fin n) ℂ (F.fil p)) : IsUnit (gram b).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro c d h
  apply b.equivFun.symm.injective
  apply Subtype.ext
  apply F.eq_of_h (Subtype.property _) (Subtype.property _)
  intro w hw
  have hl : (M.h (b.equivFun.symm c)).comp (F.fil p).subtype =
      (M.h (b.equivFun.symm d)).comp (F.fil p).subtype := by
    apply b.ext
    intro i
    exact M.symm_iff.mp ((gram_apply b c i).symm.trans ((congrFun h i).trans (gram_apply b d i)))
  exact M.symm_iff.mp (DFunLike.congr_fun hl ⟨w,hw⟩)

/-- Bounds on the vectors and the coordinate functionals of one step control
both its determinant and the reciprocal. The latter uses the grade involution
*inside* the step. No positivity of `M.h` on the step is required. -/
theorem gram_bounds (b : Basis (Fin n) ℂ (F.fil p)) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ i, hlen F (b i) ≤ K)
    (hc : ∀ i (v : F.fil p), ‖b.coord i v‖ ≤ K * hlen F v) :
    ‖(gram b).det‖ ≤ (n.factorial : ℝ) * (K ^ 2) ^ n ∧
    ‖(gram b).det‖⁻¹ ≤ (n.factorial : ℝ) * (K ^ 2) ^ n := by
  constructor
  · refine det_bound _ fun i j ↦ ?_
    rw [sq]
    exact (polarization_le F (b i) (b j)).trans (mul_le_mul (hb i) (hb j) (Real.sqrt_nonneg _) hk)
  rw [← norm_inv,← Ring.inverse_eq_inv,← Matrix.det_nonsing_inv]
  let w (j : Fin n) := b.equivFun.symm (fun i ↦ (gram b)⁻¹ i j)
  have hw (i j : Fin n) : M.h (b i) (w j) = if i = j then 1 else 0 := by
    unfold w
    rw [← gram_apply,← Matrix.one_apply]
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j)
      (Matrix.mul_nonsing_inv _ (gram_unit b))
  have hdual (j : Fin n) : (M.h (w j)).comp (F.fil p).subtype = b.coord j := by
    apply b.ext
    intro i
    change M.h (w j) (b i) = b.coord j (b i)
    rw [← M.symm.eq (b i) (w j),hw]
    simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have hlen_w (j : Fin n) : hlen F (w j) ≤ K := by
    let y : F.fil p := ⟨parity F (w j),parity_mem (w j).property⟩
    have hy : M.h (w j) (parity F (w j)) = b.coord j y := DFunLike.congr_fun (hdual j) y
    have hs : hlen F (w j) ^ 2 ≤ K * hlen F (w j) := by
      calc
        _ = (M.h (w j) (parity F (w j))).re := by
          rw [hlen,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ F.mass_nonneg _ _)),h_parity_re]
        _ ≤ ‖b.coord j y‖ := by rw [hy]; exact Complex.re_le_norm _
        _ ≤ K * hlen F y := hc j y
        _ = _ := by rw [show hlen F y = hlen F (w j) from parity_len F (w j)]
    rcases (Real.sqrt_nonneg (∑ i ∈ M.steps, F.mass i (w j))).eq_or_lt with h|h
    · exact (show hlen F (w j) = 0 from h.symm).trans_le hk
    · rw [sq] at hs
      exact le_of_mul_le_mul_right hs h
  refine det_bound _ fun i j ↦ ?_
  have hij : b.coord i (w j) = (gram b)⁻¹ i j := by
    change b.equivFun (b.equivFun.symm _) i = _
    rw [LinearEquiv.apply_symm_apply]
  rw [← hij, sq]
  exact (hc i (w j)).trans (mul_le_mul_of_nonneg_left (hlen_w j) hk)

/-- Coordinates in a fixed graph chart. This formula is independent of
proofs of membership in the hood and makes sense also off the chart. -/
def columns (B : Flag M) (p : ℤ) (v : Fin (stepRank B p) → V) :
    Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  let π := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  Matrix.of fun i j ↦ (finBasis ℂ (B.fil p)).coord i (π (v j))

/-- Full determinant coefficient, not the product indexed by strict jumps. -/
def coefficient (B : Flag M) (v : ∀ p, Fin (stepRank B p) → V) : ℂ :=
  ∏ p ∈ M.steps, (columns B p (v p)).det

theorem hol_coefficient {X : Type} [TopologicalSpace X] [Plots X] {x : X}
    {v : X → ∀ p, Fin (stepRank B p) → V}
    (hv : ∀ p ∈ M.steps, ∀ i (l : V →ₗ[ℂ] ℂ), HolAt (fun t ↦ l (v t p i)) x) :
    HolAt (fun t ↦ coefficient B (v t)) x := by
  unfold coefficient
  apply RegAt.prod
  intro p hp
  let π := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  simp only [Matrix.det_apply']
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  exact fun i _ ↦ hv p hp i (((finBasis ℂ (B.fil p)).coord (σ i)).comp π)

theorem columns_expansion (hf : F ∈ B.hood) {v : Fin (stepRank B p) → V}
    (hv : ∀ i, v i ∈ F.fil p) (j : Fin (stepRank B p)) :
    ∑ i, columns B p v i j • graphFrame B F p i = v j := by
  let b := finBasis ℂ (B.fil p)
  let w : B.fil p := ⟨B.P p (v j), B.P_mem p (v j)⟩
  let a : B.fil p →ₗ[ℂ] V := (B.graph F p).toLinearMap.comp (B.fil p).subtype
  change (∑ i, b.repr w i • a (b i)) = v j
  simp only [← map_smul, ← map_sum, b.sum_repr]
  exact congrArg Subtype.val ((graphEquiv hf p).apply_symm_apply ⟨v j,hv j⟩)

theorem gram_columns (hf : F ∈ B.hood) (b : Basis (Fin (stepRank B p)) ℂ (F.fil p)) :
    let A := columns B p (fun i ↦ (b i : V))
    (gram b).det = conj A.det * (graphGram B F p).det * A.det := by
  let A := columns B p (fun i ↦ (b i : V))
  have hv := columns_expansion hf (p := p) (v := fun i ↦ (b i : V)) (fun i ↦ (b i).property)
  have hm (i j : Fin (stepRank B p)) : (A.conjTranspose * graphGram B F p) i j =
      M.h (b i) (graphFrame B F p j) := by
    rw [Matrix.mul_apply, ← hv i]
    simp [graphGram,Matrix.conjTranspose_apply,A]
  have h : gram b = A.conjTranspose * graphGram B F p * A := by
    ext i j
    rw [Matrix.mul_apply]
    change M.h (b i) (b j) = ∑ k, (A.conjTranspose * graphGram B F p) i k * A k j
    rw [← hv j]
    simp only [hm, map_sum, map_smul, smul_eq_mul, A, mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def]

/-- The length uses all filtration steps and does not involve a graph centre. -/
def wedgeLength {r : ℤ → ℕ} (b : ∀ p, Basis (Fin (r p)) ℂ (F.fil p)) : ℝ :=
  Real.sqrt (∏ p ∈ M.steps, ‖(gram (b p)).det‖)

omit [FiniteDimensional ℂ V] in
theorem wedgeLength_pos {r : ℤ → ℕ} (b : ∀ p, Basis (Fin (r p)) ℂ (F.fil p)) :
    0 < wedgeLength b :=
  Real.sqrt_pos.mpr (Finset.prod_pos fun p _ ↦ norm_pos_iff.mpr (gram_unit (b p)).ne_zero)

/-- In any graph chart the intrinsic wedge norm is exactly the modulus of
the explicit coefficient times the length of the graph frame. -/
theorem coefficient_spec (hf : F ∈ B.hood)
    (b : ∀ p, Basis (Fin (stepRank B p)) ℂ (F.fil p)) :
    let c := coefficient B (fun p i ↦ (b p i : V))
    c ≠ 0 ∧ wedgeLength b = ‖c‖ * Real.sqrt (pluckerMetric B F) := by
  let c := coefficient B (fun p i ↦ (b p i : V))
  have h : wedgeLength b = ‖c‖ * Real.sqrt (pluckerMetric B F) := by
    have hs : ∏ p ∈ M.steps, ‖(gram (b p)).det‖ = ‖c‖ ^ 2 * pluckerMetric B F := by
      simp only [gram_columns hf, norm_mul,Complex.norm_conj,Finset.prod_mul_distrib,
        c,coefficient,pluckerMetric,norm_prod,sq]
      ring
    rw [wedgeLength,hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_,h⟩
  intro hz
  have hp := wedgeLength_pos b
  rw [h,show c = 0 from hz,norm_zero,zero_mul] at hp
  exact lt_irrefl _ hp

/-- The growth exponent counts each filtration rank with multiplicity. -/
theorem wedgeLength_bounds {r : ℤ → ℕ} (b : ∀ p, Basis (Fin (r p)) ℂ (F.fil p))
    {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ p ∈ M.steps, ∀ i, hlen F (b p i) ≤ K)
    (hc : ∀ p ∈ M.steps, ∀ i (v : F.fil p), ‖(b p).coord i v‖ ≤ K * hlen F v) :
    let C := Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ))
    wedgeLength b ≤ C * K ^ (∑ p ∈ M.steps, r p) ∧
    (wedgeLength b)⁻¹ ≤ C * K ^ (∑ p ∈ M.steps, r p) := by
  have h (p : ℤ) (hp : p ∈ M.steps) := gram_bounds (b p) hk (hb p hp) (hc p hp)
  have he : Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ) * (K ^ 2) ^ r p) =
      Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ)) * K ^ (∑ p ∈ M.steps, r p) := by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),← pow_mul,mul_comm 2,
      pow_mul,Real.sqrt_sq (pow_nonneg hk _)]
  constructor
  · exact (Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun p hp ↦ (h p hp).1))).trans_eq he
  · rw [wedgeLength, ← Real.sqrt_inv, ← Finset.prod_inv_distrib]
    exact (Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (fun p hp ↦ (h p hp).2))).trans_eq he

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The same ordered frame, expressed in two different markings, has exactly
the full determinant transition used by the resolved Griffiths line. -/
theorem coefficient_marked {N : Model W} {C : Flag N} (e : V ≃ₗ[ℂ] W)
    (h : SameStepRanks B C) (steps : M.steps = N.steps) (hf : F ∈ B.hood)
    {u : ∀ p, Fin (stepRank B p) → V} {v : ∀ p, Fin (stepRank C p) → W}
    (hu : ∀ p ∈ M.steps, ∀ i, u p i ∈ F.fil p)
    (he : ∀ p ∈ M.steps, ∀ i, e (u p i) = v p (finCongr (h p) i)) :
    coefficient B u * markedDet e h F = coefficient C v := by
  unfold coefficient markedDet
  rw [mul_comm,← steps,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  let π := (C.P p).toLinearMap.codRestrict (C.fil p) (C.P_mem p)
  let f := finCongr (h p)
  have hm : markedChange e h F p * columns B p (u p) =
      (columns C p (v p)).submatrix f f := by
    ext i j
    rw [Matrix.mul_apply]
    let L := ((finBasis ℂ (C.fil p)).coord (f i)).comp π
    change (∑ k, L (e (graphFrame B F p k)) * columns B p (u p) k j) = L (v p (f j))
    rw [← he p hp j, ← columns_expansion hf (hu p hp) j]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [← Matrix.det_mul,hm,Matrix.det_submatrix_equiv_self]

variable {T : Type*} {l : Filter T}

/-- A convergent frame with independent limit is uniformly conditioned, including
rank zero. The inverse estimate is proved by perturbing a fixed left inverse. -/
theorem controlled_columns {u : T → Fin n → W} {a : Fin n → W}
    (ha : LinearIndependent ℂ a) (hu : ∀ i, Tendsto (fun t ↦ u t i) l (𝓝 (a i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l,
      (∀ i, ‖u t i‖ ≤ C) ∧ ∀ c : Fin n → ℂ, ‖c‖ ≤ C * ‖∑ i, c i • u t i‖ := by
  obtain ⟨g,hg⟩ := (Fintype.linearCombination ℂ a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha.fintypeLinearCombination_injective)
  let L := g.toContinuousLinearMap
  have hL (c : Fin n → ℂ) : ‖c‖ ≤ ‖L‖ * ‖∑ i, c i • a i‖ := by
    have h := L.le_opNorm (Fintype.linearCombination ℂ a c)
    have he : L (Fintype.linearCombination ℂ a c) = c := DFunLike.congr_fun hg c
    rwa [he,Fintype.linearCombination_apply] at h
  have he : Tendsto (fun t ↦ ‖L‖ * ∑ i, ‖u t i - a i‖) l (𝓝 0) := by
    have hs : Tendsto (fun t ↦ ∑ i, ‖u t i - a i‖) l (𝓝 (∑ _ : Fin n, (0 : ℝ))) := by
      apply tendsto_finsetSum
      intro i _
      simpa using ((hu i).sub (tendsto_const_nhds (x := a i))).norm
    simpa using hs.const_mul ‖L‖
  have hU : ∀ᶠ t in l, ∀ i, ‖u t i‖ < ‖a i‖ + 1 :=
    eventually_all.mpr fun i ↦ (hu i).norm.eventually_lt_const (by linarith)
  let C := max (‖a‖ + 1) (2 * ‖L‖)
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < ‖a‖ + 1) (le_max_left _ _), ?_⟩
  filter_upwards [hU,he.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with t ht hsmall
  constructor
  · exact fun i ↦ (ht i).le.trans ((add_le_add_left (norm_le_pi_norm a i) 1).trans (le_max_left _ _))
  intro c
  let y := ∑ i, c i • u t i
  let x := ∑ i, c i • a i
  have hdiff : ‖y - x‖ ≤ ‖c‖ * ∑ i, ‖u t i - a i‖ := by
    simp only [y,x, ← Finset.sum_sub_distrib, ← smul_sub, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
  have hxy : ‖x‖ ≤ ‖y‖ + ‖c‖ * ∑ i, ‖u t i - a i‖ :=
    (norm_le_norm_add_norm_sub y x).trans (add_le_add_right hdiff _)
  have hh := (hL c).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg L))
  have hs := mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg c)
  refine le_trans (b := (2 * ‖L‖) * ‖y‖) ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))
  linarith only [hh,hs]

/-- Transfer two-sided ambient Hodge estimates to the determinant line. Only
convergence of each corrected filtration basis to an independent family is
required. The limiting subspaces need not form a polarized flag or even lie in
a single graph hood. The exponent is independent of the approaching point. -/
theorem wedgeLength_growth {r : ℤ → ℕ} {A : T → Flag M}
    (b : ∀ t p, Basis (Fin (r p)) ℂ ((A t).fil p)) (g : T → W ≃ₗ[ℂ] V) {K : T → ℝ}
    (hk : ∀ᶠ t in l, 0 ≤ K t ∧ ∀ x : W,
      hlen (A t) (g t x) ≤ K t * ‖x‖ ∧ ‖x‖ ≤ K t * hlen (A t) (g t x))
    (hc : ∀ p ∈ M.steps, ∃ a : Fin (r p) → W, LinearIndependent ℂ a ∧
      ∀ i, Tendsto (fun t ↦ (g t).symm (b t p i)) l (𝓝 (a i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l,
      wedgeLength (b t) ≤ C * K t ^ (∑ p ∈ M.steps, r p) ∧
      (wedgeLength (b t))⁻¹ ≤ C * K t ^ (∑ p ∈ M.steps, r p) := by
  let u (p : ℤ) (t : T) (i : Fin (r p)) := (g t).symm (b t p i)
  have hu (p : ↥M.steps) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l,
      (∀ i, ‖u p t i‖ ≤ c) ∧ ∀ x : Fin (r p) → ℂ, ‖x‖ ≤ c * ‖∑ i, x i • u p t i‖ := by
    obtain ⟨a,ha,ht⟩ := hc p p.property
    exact controlled_columns (u := u p) ha ht
  choose c _hc h using hu
  obtain ⟨d,hd⟩ := Finite.bddAbove_range c
  let U := max 1 d
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcu (p : ↥M.steps) : c p ≤ U := (hd (Set.mem_range_self p)).trans (le_max_right _ _)
  let D := ∑ p ∈ M.steps, r p
  let C := Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ))
  have hC : 0 < C := Real.sqrt_pos.mpr (Finset.prod_pos fun p _ ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨C * U ^ D, mul_pos hC (pow_pos hU _), ?_⟩
  filter_upwards [hk,eventually_all.mpr h] with t ht hs
  have hg (v : V) : hlen (A t) v ≤ K t * ‖(g t).symm v‖ ∧
      ‖(g t).symm v‖ ≤ K t * hlen (A t) v := by
    simpa only [LinearEquiv.apply_symm_apply] using ht.2 ((g t).symm v)
  have hb (p : ℤ) (hp : p ∈ M.steps) (i : Fin (r p)) : hlen (A t) (b t p i) ≤ U * K t := by
    rw [mul_comm U]
    exact (hg _).1.trans (mul_le_mul_of_nonneg_left
      (((hs ⟨p,hp⟩).1 i).trans (hcu ⟨p,hp⟩)) ht.1)
  have hv (p : ℤ) (hp : p ∈ M.steps) (i : Fin (r p)) (v : (A t).fil p) :
      ‖(b t p).coord i v‖ ≤ U * K t * hlen (A t) v := by
    let x := (b t p).equivFun v
    have hx : ∑ j, x j • u p t j = (g t).symm v := by
      have he := congrArg (fun z : (A t).fil p ↦ (g t).symm z) ((b t p).sum_repr v)
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul] at he
      exact he
    have hh := (hs ⟨p,hp⟩).2 x
    rw [show (∑ j, x j • u (⟨p,hp⟩ : ↥M.steps) t j) = (g t).symm v from hx] at hh
    rw [mul_assoc]
    exact (norm_le_pi_norm x i).trans (hh.trans (mul_le_mul (hcu ⟨p,hp⟩) (hg v).2
      (norm_nonneg _) hU.le))
  have hm := wedgeLength_bounds (b t) (mul_nonneg hU.le ht.1) hb hv
  simpa only [C,D,mul_pow,← mul_assoc] using hm

end Higgs.Plucker.VolumeBound

namespace Higgs.Plucker.Transverse

/-! ## Normalization from the limiting directions of the corrected steps

All directions in this section are in the *corrected ambient space*, not in a
polarized compact dual. The only condition on their accumulation is a bound on
the dimension of their span. We do not postulate bases with independent limits,
or a limiting polarization. The readouts are chosen once, before the choice of
a marking or a graph hood. -/

variable {T : Type*} {l : Filter T} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {n : ℕ}

/-- Upper limit of a family of subspaces, tested in the ambient vector space.
This definition makes sense along the punctured neighbourhood filter, without
choosing a sequence of points or an ordering of the components. -/
def limitSpan (l : Filter T) (E : T → Submodule ℂ W) : Submodule ℂ W :=
  Submodule.span ℂ {x | ∀ U ∈ 𝓝 x, ∃ᶠ t in l, ∃ w ∈ U, w ∈ E t}

/-- A fixed finite family of linear forms. The same rows can be applied at
any marking, even though the lengths of the row lists depend on the ranks. -/
def readout (a : ℕ → W →ₗ[ℂ] ℂ) (n : ℕ) : W →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi (fun i ↦ a i.val)

/-- Extend coordinates of a basis of the limiting subspace to the ambient
space, padding with zero rows if the rank bound is not sharp. -/
theorem exists_readout (U : Submodule ℂ W) (hd : finrank ℂ U ≤ n) :
    ∃ a : ℕ → W →ₗ[ℂ] ℂ, ∀ x ∈ U, readout a n x = 0 → x = 0 := by
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let b := finBasis ℂ U
  let a : ℕ → W →ₗ[ℂ] ℂ := fun i ↦ if h : i < finrank ℂ U then (b.coord ⟨i,h⟩).comp g else 0
  refine ⟨a,fun x hx h ↦ ?_⟩
  let y : U := ⟨x,hx⟩
  have hy : g x = y := DFunLike.congr_fun hg y
  have hz : b.repr y = 0 := by
    ext i
    have he := congrFun h ⟨i.val,lt_of_lt_of_le i.isLt hd⟩
    change a i.val x = 0 at he
    simp only [a,dite_eq_left i.isLt,LinearMap.comp_apply,hy,Basis.coord_apply] at he
    exact he
  exact congrArg Subtype.val (b.repr.injective (hz.trans (map_zero b.repr).symm))

/-- Compactness of the unit sphere turns an injectivity test on limiting
vectors into a uniform inverse estimate on *all* nearby subspaces. -/
theorem uniform_inverse {E : T → Submodule ℂ W} (L : W →ₗ[ℂ] (Fin n → ℂ))
    (hi : ∀ x ∈ limitSpan l E, L x = 0 → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l, ∀ w ∈ E t, ‖w‖ ≤ C * ‖L w‖ := by
  let P (s : Set W) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, ∀ w ∈ s, w ∈ E t → c ≤ ‖L w‖
  have hp : P (Metric.sphere (0 : W) 1) := by
    apply (isCompact_sphere (0 : W) 1).induction_on (p := P)
    · exact ⟨1,one_pos,Eventually.of_forall fun _ _ hw ↦ by cases hw⟩
    · rintro s u hsu ⟨c,hc,h⟩
      exact ⟨c,hc,h.mono fun _ ht w hw ↦ ht w (hsu hw)⟩
    · rintro s u ⟨a,ha,h⟩ ⟨b,hb,k⟩
      refine ⟨min a b,lt_min ha hb,?_⟩
      filter_upwards [h,k] with t ht kt w hw hw'
      rcases hw with hs|hu
      · exact (min_le_left _ _).trans (ht w hs hw')
      · exact (min_le_right _ _).trans (kt w hu hw')
    intro x hx
    by_cases he : ∀ U ∈ 𝓝 x, ∃ᶠ t in l, ∃ w ∈ U, w ∈ E t
    · have hn : 0 < ‖L x‖ := by
        apply norm_pos_iff.mpr
        intro hz
        have h0 := hi x (Submodule.subset_span he) hz
        simp [h0] at hx
      have hcont : ContinuousAt (fun y ↦ ‖L y‖) x := L.continuous_of_finiteDimensional.continuousAt.norm
      exact ⟨{y | ‖L x‖ / 2 < ‖L y‖},mem_nhdsWithin_of_mem_nhds
        (hcont.eventually (lt_mem_nhds (half_lt_self hn))),‖L x‖ / 2,half_pos hn,
        Eventually.of_forall fun _ _ hw _ ↦ le_of_lt hw⟩
    push Not at he
    obtain ⟨U,hU,hu⟩ := he
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,1,one_pos,?_⟩
    filter_upwards [hu] with t ht w hw hew
    exact (ht w hw hew).elim
  obtain ⟨c,hc,h⟩ := hp
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [h] with t ht w hw
  by_cases hz : w = 0
  · simp [hz]
  have he := ht ((‖w‖ : ℂ)⁻¹ • w) (by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])
    ((E t).smul_mem _ hw)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    le_inv_mul_iff₀ (norm_pos_iff.mpr hz),mul_comm] at he
  exact (le_inv_mul_iff₀ hc).mpr he

/-- One list of rows per step and one constant work for the entire finite
filtration, with simultaneous upper and lower bounds. -/
theorem exists_uniform_rows {s : Finset ℤ} {r : ℤ → ℕ} {E : ℤ → T → Submodule ℂ W}
    (hd : ∀ p ∈ s, finrank ℂ (limitSpan l (E p)) ≤ r p) :
    ∃ (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (C : ℝ), 0 < C ∧ ∀ᶠ t in l, ∀ p ∈ s, ∀ w ∈ E p t,
      ‖w‖ ≤ C * ‖readout (a p) (r p) w‖ ∧ ‖readout (a p) (r p) w‖ ≤ C * ‖w‖ := by
  choose a ha using fun p : ↥s ↦ exists_readout _ (hd p p.property)
  choose c hc h using fun p : ↥s ↦ uniform_inverse _ (ha p)
  let L (p : ↥s) := (readout (a p) (r p)).toContinuousLinearMap
  obtain ⟨d,hd'⟩ := Finite.bddAbove_range (fun p : ↥s ↦ max (c p) ‖L p‖)
  let C := max 1 d
  let A : ℤ → ℕ → W →ₗ[ℂ] ℂ := fun p ↦ if hp : p ∈ s then a ⟨p,hp⟩ else 0
  refine ⟨A,C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [eventually_all.mpr h] with t ht p hp w hw
  let j : ↥s := ⟨p,hp⟩
  have hb : max (c j) ‖L j‖ ≤ C := (hd' (Set.mem_range_self j)).trans (le_max_right _ _)
  simp only [A,dite_eq_left hp]
  exact ⟨(ht j w hw).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) (norm_nonneg _)),
    ((L j).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hb) (norm_nonneg _))⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B F : Flag M} {p : ℤ}

open VolumeBound

/-- Read the graph basis after sending it to the common corrected space. -/
def readMatrix (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (B F : Flag M) (g : V ≃ₗ[ℂ] W) (p : ℤ) :
    Matrix (Fin (stepRank B p)) (Fin (stepRank B p)) ℂ :=
  Matrix.of fun i j ↦ a p i.val (g (graphFrame B F p j))

/-- Coefficient of the readout-normalized volume in the graph frame. The
inverse here is important: the graph columns map *to* the fixed coordinates. -/
def scalar (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (B F : Flag M) (g : V ≃ₗ[ℂ] W) : ℂ :=
  (∏ p ∈ M.steps, (readMatrix a B F g p).det)⁻¹

omit [FiniteDimensional ℂ W] in
/-- Scalar probes of the ambient change of frame suffice; no holomorphic
filtration basis in the corrected trivialization is an input. -/
theorem hol_scalar {X : Type} [TopologicalSpace X] [Plots X] {x : X}
    (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) {q : X → Flag M} {g : X → V ≃ₗ[ℂ] W}
    (hq : HolAt q x) (hb : q x ∈ B.hood)
    (hg : ∀ v (u : W →ₗ[ℂ] ℂ), HolAt (fun t ↦ u (g t v)) x)
    (hne : scalar a B (q x) (g x) ≠ 0) : HolAt (fun t ↦ scalar a B (q t) (g t)) x := by
  have he (p : ℤ) (hp : p ∈ M.steps) (i : Fin (stepRank B p)) (u : W →ₗ[ℂ] ℂ) :
      HolAt (fun t ↦ u (g t (graphFrame B (q t) p i))) x := by
    let b := finBasis ℂ V
    have hv (t : X) : u (g t (graphFrame B (q t) p i)) =
        ∑ j, b.coord j (graphFrame B (q t) p i) * u (g t (b j)) := by
      simp only [Basis.coord_apply, ← smul_eq_mul, ← map_smul, ← map_sum,b.sum_repr]
    simp_rw [hv]
    exact RegAt.sum fun j _ ↦ ((hol_graph_entry hb hp i (b.coord j)).comp hq).mul (hg (b j) u)
  unfold scalar at *
  refine RegAt.inv ?_ (fun h ↦ hne (by rw [h,inv_zero]))
  apply RegAt.prod
  intro p hp
  simp only [readMatrix,Matrix.det_apply',Matrix.of_apply]
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  apply RegAt.prod
  exact fun j _ ↦ he p hp j (a p (σ j).val)

omit [FiniteDimensional ℂ W] in
/-- Change of marking for these explicit coefficients. Unlike the proof via
an ordered basis, this identity does not require prechosen compatible frames.
Even the totalized formula off the pivot locus is equivariant. -/
theorem scalar_marked {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [FiniteDimensional ℂ V'] {N : Model V'} {C R : Flag N}
    (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (e : V ≃ₗ[ℂ] V') (h : SameStepRanks B C)
    (hs : M.steps = N.steps) (he : Carries e F R) (hb : F ∈ B.hood) (hc : R ∈ C.hood)
    {g : V ≃ₗ[ℂ] W} {k : V' ≃ₗ[ℂ] W} (hcorr : ∀ v, k (e v) = g v) :
    scalar a B F g * markedDet e h F = scalar a C R k := by
  have hm (p : ℤ) : readMatrix a B F g p =
      (readMatrix a C R k p).submatrix (finCongr (h p)) (finCongr (h p)) * markedChange e h F p := by
    ext i j
    rw [Matrix.mul_apply]
    change a p i.val (g (graphFrame B F p j)) =
      ∑ l, a p i.val (k (graphFrame C R p (finCongr (h p) l))) * markedChange e h F p l j
    rw [← hcorr, ← markedChange_expansion h he hc p j]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  have hd : (∏ p ∈ M.steps, (readMatrix a B F g p).det) =
      (∏ p ∈ N.steps, (readMatrix a C R k p).det) * markedDet e h F := by
    rw [← hs,markedDet,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hm,Matrix.det_mul,Matrix.det_submatrix_equiv_self]
  rw [scalar,hd,mul_inv, mul_assoc,inv_mul_cancel₀ (markedDet_ne h he hb hc),mul_one,scalar]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
/-- Construct the actual basis by restricting the fixed readout to one moving
step; invertibility follows from the norm estimate and the intrinsic rank. -/
theorem basis_of_readout (a : ℕ → W →ₗ[ℂ] ℂ) (g : V ≃ₗ[ℂ] W) (hr : stepRank F p = n)
    {C : ℝ} (hc : ∀ v ∈ F.fil p, ‖g v‖ ≤ C * ‖readout a n (g v)‖) :
    ∃ b : Basis (Fin n) ℂ (F.fil p), ∀ v : F.fil p, ∀ i, b.coord i v = a i.val (g v) := by
  let L := (readout a n).comp (g.toLinearMap.comp (F.fil p).subtype)
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change readout a n (g v) = 0 at hv
    have h := hc v v.property
    rw [hv,norm_zero,mul_zero] at h
    exact Subtype.ext (g.injective ((norm_le_zero_iff.mp h).trans (map_zero g).symm))
  let e := LinearEquiv.ofInjectiveOfFinrankEq L hi (by rw [finrank_pi,Fintype.card_fin]; exact hr)
  refine ⟨Basis.ofEquivFun e,fun v i ↦ ?_⟩
  rw [Basis.coord_apply,Basis.ofEquivFun_repr_apply]
  rfl

omit [FiniteDimensional ℂ W] in
/-- Intrinsic determinant computation for the normalized basis. -/
theorem coefficient_eq_scalar (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (g : V ≃ₗ[ℂ] W) (hf : F ∈ B.hood)
    (b : ∀ p, Basis (Fin (stepRank B p)) ℂ (F.fil p))
    (h : ∀ p ∈ M.steps, ∀ v : F.fil p, ∀ i, (b p).coord i v = a p i.val (g v)) :
    coefficient B (fun p i ↦ (b p i : V)) = scalar a B F g := by
  have hm (p : ℤ) (hp : p ∈ M.steps) :
      readMatrix a B F g p * columns B p (fun i ↦ (b p i : V)) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have he := columns_expansion hf (v := fun i ↦ (b p i : V)) (fun i ↦ (b p i).property) j
    have h' := congrArg (fun v ↦ a p i.val (g v)) he
    simp only [map_sum,map_smul,smul_eq_mul,← h p hp, Basis.coord_apply,Basis.repr_self_apply] at h'
    simpa only [readMatrix,Matrix.of_apply,mul_comm,eq_comm] using h'
  apply eq_inv_of_mul_eq_one_right
  rw [coefficient,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p hp ↦ by rw [← Matrix.det_mul, hm p hp,Matrix.det_one]

/-- Metric length of the explicit coefficient, computed using the graph
metric. There is no choice of a vector in a line in this definition. -/
def length (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (B F : Flag M) (g : V ≃ₗ[ℂ] W) : ℝ :=
  ‖scalar a B F g‖ * Real.sqrt (pluckerMetric B F)

omit [FiniteDimensional ℂ W] in
/-- Pointwise estimate. The bounds use the corrected *ambient* norm and a
single transverse projection for each step, not determinant estimates on the
filtration or any metric on its limiting subspaces. -/
theorem scalar_bounds (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (g : V ≃ₗ[ℂ] W) (hf : F ∈ B.hood)
    {r : ℤ → ℕ} (hr : ∀ p ∈ M.steps, stepRank F p = r p)
    {C K : ℝ} (hc : 0 < C) (hk : 0 ≤ K)
    (hg : ∀ v, hlen F v ≤ K * ‖g v‖ ∧ ‖g v‖ ≤ K * hlen F v)
    (ha : ∀ p ∈ M.steps, ∀ v ∈ F.fil p, ‖g v‖ ≤ C * ‖readout (a p) (r p) (g v)‖ ∧
      ‖readout (a p) (r p) (g v)‖ ≤ C * ‖g v‖) :
    let D := Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ)) * (C * K) ^ (∑ p ∈ M.steps, r p)
    scalar a B F g ≠ 0 ∧ length a B F g ≤ D ∧ (length a B F g)⁻¹ ≤ D := by
  have hr' (p) (hp : p ∈ M.steps) : stepRank B p = r p := (stepRank_eq hf p).symm.trans (hr p hp)
  have hu (p) (hp : p ∈ M.steps) (v) (hv : v ∈ F.fil p) :
      ‖g v‖ ≤ C * ‖readout (a p) (stepRank B p) (g v)‖ ∧
      ‖readout (a p) (stepRank B p) (g v)‖ ≤ C * ‖g v‖ := by
    rw [hr' p hp]; exact ha p hp v hv
  have hex (p : ℤ) : ∃ b : Basis (Fin (stepRank B p)) ℂ (F.fil p),
      p ∈ M.steps → ∀ v : F.fil p, ∀ i, b.coord i v = a p i.val (g v) := by
    by_cases hp : p ∈ M.steps
    · obtain ⟨b,hb⟩ := basis_of_readout (a p) g (stepRank_eq hf p) (C := C)
        (fun v hv ↦ (hu p hp v hv).1)
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨(finBasis ℂ (B.fil p)).map (graphEquiv hf p),fun h ↦ (hp h).elim⟩
  choose b hb using hex
  have hn (p) (hp : p ∈ M.steps) (i) : hlen F (b p i) ≤ C * K := by
    have he : readout (a p) (stepRank B p) (g (b p i)) = Pi.single i 1 := by
      ext j
      change a p j.val (g (b p i)) = _
      rw [← hb p hp, Basis.coord_apply, Basis.repr_self_apply]
      simp [Pi.single_apply,eq_comm]
    have hv := (hu p hp _ (b p i).property).1
    rw [he,Pi.norm_single,norm_one,mul_one] at hv
    exact (hg _).1.trans ((mul_le_mul_of_nonneg_left hv hk).trans_eq (mul_comm _ _))
  have hd (p) (hp : p ∈ M.steps) (i) (v : F.fil p) : ‖(b p).coord i v‖ ≤ C * K * hlen F v := by
    rw [hb p hp, mul_assoc]
    exact (norm_le_pi_norm (readout (a p) (stepRank B p) (g v)) i).trans
      ((hu p hp _ v.property).2.trans (mul_le_mul_of_nonneg_left (hg _).2 hc.le))
  have hv := wedgeLength_bounds b (mul_nonneg hc.le hk) hn hd
  have hs := coefficient_spec hf b
  dsimp only at hs hv ⊢
  rw [coefficient_eq_scalar a g hf b hb] at hs
  have he : wedgeLength b = length a B F g := hs.2
  have hprod : (∏ p ∈ M.steps, ((stepRank B p).factorial : ℝ)) =
      ∏ p ∈ M.steps, ((r p).factorial : ℝ) := Finset.prod_congr rfl fun p hp ↦ by rw [hr' p hp]
  have hsum : (∑ p ∈ M.steps, stepRank B p) = ∑ p ∈ M.steps, r p := Finset.sum_congr rfl hr'
  rw [he,hprod,hsum] at hv
  exact ⟨hs.1,hv⟩

/-- No marked basis is supplied. At every nearby point the estimate holds
in *every* graph hood containing the flag, with the same readout and constant.
Here `g` carries a marked vector back to the corrected ambient space. -/
theorem exists_scalar_growth {q : T → Flag M} {g : T → V ≃ₗ[ℂ] W} {r : ℤ → ℕ} {K : T → ℝ}
    (hr : ∀ᶠ t in l, ∀ p ∈ M.steps, stepRank (q t) p = r p)
    (hg : ∀ᶠ t in l, 0 ≤ K t ∧ ∀ v,
      hlen (q t) v ≤ K t * ‖g t v‖ ∧ ‖g t v‖ ≤ K t * hlen (q t) v)
    (hd : ∀ p ∈ M.steps, finrank ℂ (limitSpan l (fun t ↦ ((q t).fil p).map (g t).toLinearMap)) ≤ r p) :
    ∃ (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (A : ℝ), 0 < A ∧ ∀ᶠ t in l, ∀ B : Flag M, q t ∈ B.hood →
      scalar a B (q t) (g t) ≠ 0 ∧
      length a B (q t) (g t) ≤ A * K t ^ (∑ p ∈ M.steps, r p) ∧
      (length a B (q t) (g t))⁻¹ ≤ A * K t ^ (∑ p ∈ M.steps, r p) := by
  obtain ⟨a,C,hc,h⟩ := exists_uniform_rows (E := fun p t ↦ ((q t).fil p).map (g t).toLinearMap) hd
  let d := ∑ p ∈ M.steps, r p
  let A := Real.sqrt (∏ p ∈ M.steps, ((r p).factorial : ℝ))
  have hA : 0 < A := Real.sqrt_pos.mpr (Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨a,A * C ^ d,mul_pos hA (pow_pos hc d),?_⟩
  filter_upwards [hr,hg,h] with t ht hk hu B hb
  have hs := scalar_bounds a (g t) hb ht hc hk.1 hk.2 (fun p hp v hv ↦ hu p hp _ ⟨v,hv,rfl⟩)
  simpa only [A,d,mul_pow,← mul_assoc] using hs


open Deng

/-- Both powers (including degree zero) are controlled using only a slow
ambient bound, not any estimates on powers of determinants. -/
theorem slow_of_power_bound {ρ K f : T → ℝ} {C : ℝ} {d : ℕ}
    (hr : ∀ᶠ t in l, 0 < ρ t) (hk : ∀ᶠ t in l, 1 ≤ K t) (hs : Slow l ρ K)
    (hc : 0 < C) (hb : ∀ᶠ t in l, f t ≤ C * K t ^ d) : Slow l ρ f := by
  have h0 := hk.mono fun _ ht ↦ zero_le_one.trans ht
  have hp (n : ℕ) : Slow l ρ (fun t ↦ K t ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using (hs.mono (b := fun _ ↦ 1) hk)
    | succ n ih =>
      simp only [pow_succ]
      exact ih.mul hs hr (h0.mono fun _ ht ↦ pow_nonneg ht _) h0
  exact ((hp d).bounded_mul (b := fun _ ↦ C) hc (Eventually.of_forall fun _ ↦ le_rfl)
    (h0.mono fun _ ht ↦ pow_nonneg ht _)).mono hb

end Higgs.Plucker.Transverse

namespace Higgs.Plucker.Transverse

/-! ## Analytic columns across a crossing

Only the corrected subspaces have to be single valued. Their generators can
be chosen independently in each graph chart on the punctured set. Cramer's
rule and uniqueness for a *fixed* readout remove the dependence on those
choices before applying the removable singularity theorem. -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {n d : ℕ} {E : Cn n → Submodule ℂ W} {x : Cn n} {A : Finset (Fin n)}

/-- Independent generators at a point with local analytic representatives in
`E`. There is no limit, norm bound or coherence condition on the generators. -/
def HasColumns (E : Cn n → Submodule ℂ W) (d : ℕ) (x : Cn n) : Prop :=
  ∃ v : Fin d → Cn n → W, LinearIndependent ℂ (fun i ↦ v i x) ∧
    ∀ i, AnalyticAt ℂ (v i) x ∧ ∀ᶠ y in 𝓝 x, v i y ∈ E y

/-- A holomorphic local branch suffices, even if the original choice of lift
is discontinuous. The only compatibility used here is inclusion in `E`. -/
theorem hasColumns_of_graph {M : Model W} {Q : Cn n → Flag M} {p : ℤ}
    {z : Cn n → Cn n} {g : Cn n → W ≃ₗ[ℂ] W} (hz : AnalyticAt ℂ z x)
    (hq : Horizontal (fun w ↦ (Q w).fil) (z x)) (hr : stepRank (Q (z x)) p = d)
    (hg : ∀ v : Cn n → W, AnalyticAt ℂ v x → AnalyticAt ℂ (fun w ↦ g w (v w)) x)
    (he : ∀ᶠ w in 𝓝 x, ∀ v ∈ (Q (z w)).fil p, g w v ∈ E w) :
    HasColumns E d x := by
  subst d
  let B := Q (z x)
  refine ⟨fun i w ↦ g w (graphFrame B (Q (z w)) p i),?_,fun i ↦ ⟨?_,?_⟩⟩
  · exact (graphFrame_basis B.mem_hood p).1.map' (g x).toLinearMap (g x).ker
  · apply hg
    let ev := ContinuousLinearMap.apply ℂ W (finBasis ℂ (B.fil p) i : W)
    exact (ev.analyticAt _).comp ((hq.analyticAt_graph B.mem_hood p).comp hz)
  · filter_upwards [he] with w hw
    exact hw _ (B.graph_mem _ _ _)

private theorem analyticAt_read_det {R : Cn n → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun y ↦ R y i j) x) :
    AnalyticAt ℂ (fun y ↦ (R y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun _ _ ↦ h _ _)

/-- Local interpolation in a moving subspace. The coordinates in the
input generators are ratios of maximal minors; no choice is made at a pole. -/
theorem HasColumns.interpolate (h : HasColumns E d x) (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hi : ∀ v ∈ E x, L v = 0 → v = 0) (b : Fin d → ℂ) :
    ∃ u : Cn n → W, AnalyticAt ℂ u x ∧ ∀ᶠ y in 𝓝 x, u y ∈ E y ∧ L (u y) = b := by
  obtain ⟨v,hv,ha⟩ := h
  let R (y : Cn n) := Matrix.of (fun i j ↦ L (v j y) i)
  have hm (i j) : AnalyticAt ℂ (fun y ↦ R y i j) x :=
    ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      ((L.toContinuousLinearMap.analyticAt _).comp (ha j).1)
  have hc : LinearIndependent ℂ (R x).col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he
    apply Fintype.linearIndependent_iff.mp hv c
    apply hi
    · exact (E x).sum_mem fun i _ ↦ (E x).smul_mem _ (ha i).2.self_of_nhds
    · simp only [map_sum,map_smul]; exact he
  have hn : (R x).det ≠ 0 := ((R x).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hc))).ne_zero
  have hd := analyticAt_read_det (R := R) hm
  let u (y : Cn n) := (R y).det⁻¹ • ∑ j, ((R y).cramer b j) • v j y
  refine ⟨u,?_,?_⟩
  · apply (hd.inv hn).fun_smul
    apply Finset.analyticAt_fun_sum
    intro j _
    refine AnalyticAt.fun_smul ?_ (ha j).1
    simp only [Matrix.cramer_apply]
    apply analyticAt_read_det (R := fun y ↦ (R y).updateCol j b)
    intro i k
    by_cases hkj : k = j
    · simp only [Matrix.updateCol_apply,ite_eq_left hkj]; exact analyticAt_const
    · simp only [Matrix.updateCol_apply,ite_eq_right hkj]; exact hm i k
  · filter_upwards [hd.continuousAt.eventually_ne hn, eventually_all.mpr (fun i ↦ (ha i).2)]
      with y hy hy'
    refine ⟨(E y).smul_mem _ ((E y).sum_mem fun i _ ↦ (E y).smul_mem _ (hy' i)),?_⟩
    have he : L (∑ j, ((R y).cramer b j) • v j y) = (R y).mulVec ((R y).cramer b) := by
      ext i
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,
        dotProduct,R,Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    unfold u
    rw [map_smul,he,Matrix.mulVec_cramer,inv_smul_smul₀ hy]

/-- Complement of the coordinate hyperplanes indexed by `A`. -/
abbrev regularAxes (A : Finset (Fin n)) : Set (Cn n) := {y | (∏ i ∈ A, y i) ≠ 0}

omit [FiniteDimensional ℂ W] in
private theorem kernel_test {U : Submodule ℂ W} {L : W →ₗ[ℂ] (Fin d → ℂ)}
    {C : ℝ} (h : ∀ v ∈ U, ‖v‖ ≤ C * ‖L v‖) : ∀ v ∈ U, L v = 0 → v = 0 := by
  intro v hv he
  have hi := h v hv
  rw [he,norm_zero,mul_zero] at hi
  exact norm_le_zero_iff.mp hi

/-- The normalized column on the punctured open set is intrinsic: local
Cramer solutions agree by injectivity. No growth estimate is used here. -/
theorem punctured_readout (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] x, HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ v ∈ E y, L v = 0 → v = 0)
    (b : Fin d → ℂ) :
    ∃ f : Cn n → W, (∀ᶠ y in 𝓝[regularAxes A] x, AnalyticAt ℂ f y) ∧
      ∀ᶠ y in 𝓝[regularAxes A] x, f y ∈ E y ∧ L (f y) = b := by
  let f (y : Cn n) := Classical.epsilon fun v ↦ v ∈ E y ∧ L v = b
  have hf : ∀ᶠ y in 𝓝[regularAxes A] x, f y ∈ E y ∧ L (f y) = b := by
    filter_upwards [hv,hi] with y hy hy'
    obtain ⟨u,_,hu⟩ := hy.interpolate L hy' b
    exact Classical.epsilon_spec (p := fun v ↦ v ∈ E y ∧ L v = b) ⟨u y,hu.self_of_nhds⟩
  have ha : ∀ᶠ y in 𝓝[regularAxes A] x, AnalyticAt ℂ f y := by
    have ho : IsOpen (regularAxes A) := isOpen_ne_fun (by fun_prop) continuous_const
    have hn := (eventually_nhdsWithin_iff.mp (hf.and hi)).eventually_nhds
    filter_upwards [hv,hi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with y hy hy' hA hh
    obtain ⟨u,hu,heu⟩ := hy.interpolate L hy' b
    apply hu.congr
    filter_upwards [heu,ho.eventually_mem hA,hh] with z hz hz' hh'
    obtain ⟨⟨hfz,he⟩,hi⟩ := hh' hz'
    exact sub_eq_zero.mp (hi _ ((E z).sub_mem hz.1 hfz) (by rw [map_sub,hz.2,he,sub_self]))
  exact ⟨f,ha,hf⟩

/-- Glue the local Cramer solutions by uniqueness. The estimate is on the
subspaces alone. In particular, it is not imposed on transition matrices,
chosen generators or their analytic continuations. -/
theorem extend_readout (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] x, HasColumns E d y)
    {ε C : ℝ} (hε : ε < 1)
    (hb : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ v ∈ E y,
      ‖v‖ ≤ C * ‖∏ i ∈ A, y i‖ ^ (-ε) * ‖L v‖) (b : Fin d → ℂ) :
    ∃ g : Cn n → W, AnalyticAt ℂ g x ∧ L (g x) = b ∧
      ∀ᶠ y in 𝓝[regularAxes A] x, g y ∈ E y ∧ L (g y) = b := by
  let := FiniteDimensional.complete ℂ W
  let : (𝓝[regularAxes A] x).NeBot := frequently_iff_neBot.mp
    (Deng.regular_product (s := A) (q := fun i (y : Cn n) ↦ y i)
      (fun i _ ↦ Deng.regular_coordinate x i)).2
  obtain ⟨f,ha,hf⟩ := punctured_readout L hv (hb.mono fun _ h ↦ kernel_test h) b
  have hbound : ∀ᶠ y in 𝓝[regularAxes A] x,
      ‖f y‖ ≤ C * ‖b‖ * ‖∏ i ∈ A, y i‖ ^ (-ε) := by
    filter_upwards [hf,hb] with y hy hy'
    simpa only [hy.2,mul_right_comm C _ ‖b‖] using hy' _ hy.1
  obtain ⟨g,hg,hgf⟩ := Deng.removable_snc_of_rpow (s := A) ha hε hbound
  have he : ∀ᶠ y in 𝓝[regularAxes A] x, g y ∈ E y ∧ L (g y) = b := by
    filter_upwards [hf,hgf] with y hy hy' using hy' ▸ hy
  refine ⟨g,hg,?_,he⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (((L.toContinuousLinearMap.analyticAt _).comp hg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (he.mono fun _ h ↦ h.2)

omit [FiniteDimensional ℂ W] in
private theorem normalized_independent {L : W →ₗ[ℂ] (Fin d → ℂ)} {u : Fin d → W}
    (hu : ∀ i, L (u i) = Pi.basisFun ℂ (Fin d) i) : LinearIndependent ℂ u := by
  apply LinearIndependent.of_comp L
  rw [show L ∘ u = ⇑(Pi.basisFun ℂ (Fin d)) from funext hu]
  exact (Pi.basisFun ℂ (Fin d)).linearIndependent

/-- A single sub-first-pole estimate produces a jointly analytic frame germ,
normalized at the centre and spanning the actual steps off the crossing.
This also handles empty row lists and zero-dimensional steps. -/
theorem germs_of_subpole (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] x, HasColumns E d y)
    {ε C : ℝ} (hε : ε < 1)
    (hb : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ v ∈ E y,
      ‖v‖ ≤ C * ‖∏ i ∈ A, y i‖ ^ (-ε) * ‖L v‖) :
    ∃ u : Cn n → Fin d → W, AnalyticAt ℂ u x ∧ LinearIndependent ℂ (u x) ∧
      (∀ i, L (u x i) = Pi.basisFun ℂ (Fin d) i) ∧
      ∀ᶠ y in 𝓝[regularAxes A] x, (∀ i, L (u y i) = Pi.basisFun ℂ (Fin d) i) ∧
        LinearIndependent ℂ (u y) ∧ Submodule.span ℂ (Set.range (u y)) = E y := by
  let e := Pi.basisFun ℂ (Fin d)
  choose g hg hgx he using fun i ↦ extend_readout L hv hε hb (e i)
  refine ⟨fun y i ↦ g i y,AnalyticAt.pi hg,normalized_independent hgx,hgx,?_⟩
  filter_upwards [eventually_all.mpr he,hb] with y hy hy'
  have hL (i) := (hy i).2
  refine ⟨hL,normalized_independent hL,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩; exact (hy i).1
  · intro v hv'
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun i ↦ e.repr (L v) i, sub_eq_zero.mp (kernel_test hy' _ ?_ ?_)⟩
    · exact (E y).sub_mem ((E y).sum_mem fun i _ ↦ (E y).smul_mem _ (hy i).1) hv'
    · rw [map_sub,map_sum]
      simp only [map_smul,hL,e.sum_repr,sub_self]

/-- If the accumulation directions span at most the expected rank, compactness
chooses both the rows and their uniform inverse bound. No numerical estimate,
limiting basis, or analytic extension is an input. -/
theorem germs_of_limitSpan (hv : ∀ᶠ y in 𝓝[regularAxes A] x, HasColumns E d y)
    (hd : finrank ℂ (limitSpan (𝓝[regularAxes A] x) E) ≤ d) :
    ∃ u : Cn n → Fin d → W, LinearIndependent ℂ (u x) ∧ ∀ i,
      AnalyticAt ℂ (fun y ↦ u y i) x ∧ ∀ᶠ y in 𝓝[regularAxes A] x, u y i ∈ E y := by
  obtain ⟨a,hi⟩ := exists_readout _ hd
  obtain ⟨C,_,hc⟩ := uniform_inverse _ hi
  obtain ⟨u,hu,hx,_,he⟩ := germs_of_subpole (readout a d) hv (ε := 0) (C := C)
    zero_lt_one (by simpa only [neg_zero,Real.rpow_zero,mul_one] using hc)
  refine ⟨u,hx,fun i ↦ ⟨analyticAt_pi_iff.mp hu i,?_⟩⟩
  filter_upwards [he] with y hy
  rw [← hy.2.2]
  exact Submodule.subset_span (Set.mem_range_self i)

section NormalSlices
open Metric Asymptotics

/-! ### A nonuniform test on normal slices

The axes in `A` meet at the origin. The little-o threshold on a punctured
normal disc may depend on **all** the frozen coordinates. First fill only the
centre of that disc for the maximum principle. Pushing the maximum to the
outer circle in each deleted variable gives a joint bound without taking a
supremum of the one-variable thresholds. -/

private theorem punctured_disc_fill {f : ℂ → W} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖f z‖ ≤ δ)
    : ∃ g, DiffContOnCl ℂ g (ball 0 r) ∧ ∀ z : ℂ, z ≠ 0 → g z = f z := by
  let := FiniteDimensional.complete ℂ W
  let g := Function.update f 0 0
  have hdg : DifferentiableOn ℂ g (closedBall 0 r \ {0}) := by
    intro z hz
    have hz' : z ≠ 0 := hz.2
    have hn : ‖z‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hz.1
    apply DifferentiableAt.differentiableWithinAt
    apply (hd z hz' hn).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz'] with t ht using Function.update_of_ne ht _ _
  have ho : (fun z ↦ g z - g 0) =o[𝓝[≠] (0 : ℂ)] fun z ↦ (z - 0)⁻¹ := by
    apply isLittleO_iff.mpr
    intro δ hδ
    filter_upwards [hs δ hδ, self_mem_nhdsWithin] with z hz hz'
    have hn : z ≠ 0 := hz'
    simp only [g, Function.update_self, Function.update_of_ne hn, sub_zero, norm_inv,
      ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hn)]
    exact (mul_comm _ _).le.trans hz
  have he := Complex.differentiableOn_update_limUnder_of_isLittleO
    (closedBall_mem_nhds _ hr) hdg ho
  refine ⟨_,he.diffContOnCl_ball (c := 0) (R := r) subset_rfl,?_⟩
  intro z hz
  simp only [g,Function.update_of_ne hz]

private theorem punctured_disc_bound {f : ℂ → W} {r C : ℝ} (hr : 0 < r)
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖f z‖ ≤ δ)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≤ r) :
    ‖f w‖ ≤ C := by
  let := FiniteDimensional.complete ℂ W
  obtain ⟨g,he,hg⟩ := punctured_disc_fill hr hd hs
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    he (C := C) (z := w) (by
      intro z hz
      have hn : ‖z‖ = r := by
        simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
      have hn' : z ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr)
      rw [hg z hn']; exact hb z hn) (by
        rw [closure_ball _ hr.ne', mem_closedBall, dist_zero_right]; exact hw')
  rwa [hg w hw] at h

private theorem update_in_box {r : ℝ} (hr : 0 < r) {y : Cn n}
    (hy : y ∈ closedBall 0 r) (hy' : y ∈ regularAxes A) (i : Fin n)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ r) :
    Function.update y i z ∈ closedBall 0 r ∩ regularAxes A := by
  constructor
  · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le] at hy ⊢
    intro j
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using hz'
    · rw [Function.update_of_ne h]; exact hy j
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using hz
    · rw [Function.update_of_ne h]; exact Finset.prod_ne_zero_iff.mp hy' j hj

/-- Joint boundedness from separate sub-first-pole tests. No rate, radius or
constant common to different punctured discs is needed. -/
theorem bounded_of_axis_littleO {f : Cn n → W}
    (ha : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f y)
    (hs : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖f (Function.update y i z)‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ‖f y‖ ≤ C := by
  obtain ⟨r,hr,hbox⟩ := nhds_basis_closedBall.eventually_iff.mp
    (eventually_nhdsWithin_iff.mp (ha.and hs))
  let K := closedBall (0 : Cn n) r ∩ {y | ∀ i ∈ A, ‖y i‖ = r}
  have hk : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i).norm continuous_const
  have hcont : ContinuousOn f K := by
    intro y hy
    have hreg : y ∈ regularAxes A := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      norm_pos_iff.mp ((hy.2 i hi).symm ▸ hr)
    exact (hbox hy.1 hreg).1.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hcont
  have aux (S : Finset (Fin n)) (hS : S ⊆ A) (y : Cn n) (hy : y ∈ closedBall 0 r)
      (hy' : y ∈ regularAxes A) (he : ∀ i ∈ A, i ∉ S → ‖y i‖ = r) : ‖f y‖ ≤ C := by
    induction S using Finset.induction_on generalizing y with
    | empty => exact hC y ⟨hy,fun i hi ↦ he i hi (Finset.notMem_empty i)⟩
    | @insert i S _ ih =>
      have hi : i ∈ A := hS (Finset.mem_insert_self _ _)
      have hn := Finset.prod_ne_zero_iff.mp hy' i hi
      have hn' : ‖y i‖ ≤ r := (norm_le_pi_norm y i).trans (by
        simpa only [mem_closedBall,dist_zero_right] using hy)
      have hdt (z : ℂ) : DifferentiableAt ℂ (fun w ↦ Function.update y i w) z := by
        apply differentiableAt_pi.mpr
        intro j
        by_cases hj : j = i
        · subst j; simp only [Function.update_self]; exact differentiableAt_id
        · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
      have hb (z : ℂ) (hz : ‖z‖ = r) : ‖f (Function.update y i z)‖ ≤ C := by
        obtain ⟨h1,h2⟩ := update_in_box hr hy hy' i (norm_pos_iff.mp (hz.symm ▸ hr)) hz.le
        apply ih (fun _ hj ↦ hS (Finset.mem_insert_of_mem hj)) _ h1 h2
        intro j hj hj'
        by_cases hji : j = i
        · subst j; rwa [Function.update_self]
        · rw [Function.update_of_ne hji]; exact he j hj (by simp [hji,hj'])
      have hd (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ r) :
          DifferentiableAt ℂ (fun w ↦ f (Function.update y i w)) z := by
        obtain ⟨h1,h2⟩ := update_in_box hr hy hy' i hz hz'
        exact (hbox h1 h2).1.differentiableAt.comp z (hdt z)
      simpa only [Function.update_eq_self] using
        punctured_disc_bound hr hd ((hbox hy hy').2 i hi) hb hn hn'
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
    with y hy' hy
  exact (aux A (fun _ h ↦ h) y hy hy' fun _ hi h ↦ (h hi).elim).trans (le_max_right _ _)

/-- Sub-first-pole test along individual normal discs. The same linear
projection is used throughout, but the little-o thresholds are *not* uniform
in the other variables. This test by itself does not exclude a nontrivial
kernel on another divisor inside the punctured open set. -/
def AxisLittleO (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ E (Function.update y i z), ‖z‖ * ‖v‖ ≤ δ * ‖L v‖

private theorem normal_littleO_of_limitSpan (L : W →ₗ[ℂ] (Fin d → ℂ))
    {y : Cn n} {i : Fin n}
    (hi : ∀ v ∈ limitSpan (𝓝[≠] (0 : ℂ)) (fun z ↦ E (Function.update y i z)),
      L v = 0 → v = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ E (Function.update y i z), ‖z‖ * ‖v‖ ≤ δ * ‖L v‖ := by
  obtain ⟨C,hC,hb⟩ := uniform_inverse L hi
  filter_upwards [hb, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (div_pos hδ hC))]
    with z hz hz' v hv
  have hn : ‖z‖ ≤ δ / C := by simpa only [mem_closedBall,dist_zero_right] using hz'
  calc
    ‖z‖ * ‖v‖ ≤ ‖z‖ * (C * ‖L v‖) := mul_le_mul_of_nonneg_left (hz v hv) (norm_nonneg _)
    _ ≤ δ * ‖L v‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hn) (norm_nonneg _)

/-- A geometric variant of the separate test. There is no common limit-span
hypothesis at the crossing: compactness is used on each normal disc separately. -/
theorem axisLittleO_of_slice_limitSpan (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ i ∈ A,
      ∀ v ∈ limitSpan (𝓝[≠] (0 : ℂ)) (fun z ↦ E (Function.update y i z)),
        L v = 0 → v = 0) : AxisLittleO A E L := by
  filter_upwards [hi] with y hy i hi' δ hδ
  exact normal_littleO_of_limitSpan L (hy i hi') δ hδ

private theorem bounded_punctured_column (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hs : AxisLittleO A E L) {f : Cn n → W}
    (ha : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f y)
    (hf : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), f y ∈ E y ∧ ‖L (f y)‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ‖f y‖ ≤ C := by
  apply bounded_of_axis_littleO ha
  obtain ⟨r,hr,hbox⟩ := nhds_basis_closedBall.eventually_iff.mp (eventually_nhdsWithin_iff.mp hf)
  filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
    with y hy hy' hball i hi δ hδ
  filter_upwards [hy i hi δ hδ,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)] with z hz hz' hb
  obtain ⟨h1,h2⟩ := update_in_box hr hball hy' i (z := z) hz' (by
    simpa only [mem_closedBall,dist_zero_right] using hb)
  obtain ⟨hm,he⟩ := hbox h1 h2
  simpa only [he,mul_one] using hz _ hm

private theorem uniform_inverse_of_bounded_columns (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hbnd : ∀ {f : Cn n → W}, (∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f y) →
      (∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), f y ∈ E y ∧ ‖L (f y)‖ = 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ‖f y‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ := by
  let e := Pi.basisFun ℂ (Fin d)
  choose u ha hu using fun i ↦ punctured_readout L hv hi (e i)
  have hb (i : Fin d) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ‖u i y‖ ≤ C := by
    apply hbnd (ha i)
    filter_upwards [hu i] with y hy
    exact ⟨hy.1,by rw [hy.2, Pi.basisFun_apply, Pi.norm_single, norm_one]⟩
  choose C hpos hC using hb
  refine ⟨max 1 (∑ i, C i),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [hi,eventually_all.mpr hu,eventually_all.mpr hC] with y hy huy hby v hv'
  have he (i : Fin d) := (huy i).2
  have hx : (∑ i, e.repr (L v) i • u i y) = v := by
    refine sub_eq_zero.mp (hy _ ((E y).sub_mem ((E y).sum_mem fun i _ ↦
      (E y).smul_mem _ (huy i).1) hv') ?_)
    rw [map_sub,map_sum]
    simp only [map_smul,he,e.sum_repr,sub_self]
  calc
    ‖v‖ = ‖∑ i, e.repr (L v) i • u i y‖ := by rw [hx]
    _ ≤ ∑ i, ‖e.repr (L v) i • u i y‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * ‖L v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm, Pi.basisFun_repr]
      exact mul_le_mul (hby i) (norm_le_pi_norm _ i) (norm_nonneg _) (hpos i).le
    _ ≤ max 1 (∑ i, C i) * ‖L v‖ := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Separate normal tests yield a *uniform* inverse estimate at the crossing.
The kernel condition on the punctured set is essential for the canonical
columns to be analytic on the whole punctured polydisc. No limiting flag,
joint growth bound, or extension of any column is assumed. -/
theorem uniform_inverse_of_axis_littleO (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : AxisLittleO A E L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ := by
  exact uniform_inverse_of_bounded_columns L hv hi (bounded_punctured_column L hs)

/-- Analytic normalized frames, including at the crossing, from pointwise
normal-disc estimates. Only the punctured fibres are identified with `E`. -/
theorem germs_of_axis_littleO (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : AxisLittleO A E L) :
    ∃ u : Cn n → Fin d → W, AnalyticAt ℂ u 0 ∧ LinearIndependent ℂ (u 0) ∧
      (∀ i, L (u 0 i) = Pi.basisFun ℂ (Fin d) i) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ i, L (u y i) = Pi.basisFun ℂ (Fin d) i) ∧
        LinearIndependent ℂ (u y) ∧ Submodule.span ℂ (Set.range (u y)) = E y := by
  obtain ⟨C,_,hc⟩ := uniform_inverse_of_axis_littleO L hv hi hs
  exact germs_of_subpole L hv (ε := 0) (C := C) zero_lt_one (by
    simpa only [neg_zero,Real.rpow_zero,mul_one] using hc)

/-- The local evaluation identity uses only the germ of an independent frame.
The comparison rows on a punctured fibre need not depend analytically on it. -/
theorem exists_plucker_of_analytic_span {m : ℕ} (b : Basis (Fin m) ℂ W)
    {u : Cn n → Fin d → W} (hu : AnalyticAt ℂ u 0) (hu0 : LinearIndependent ℂ (u 0))
    (he : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y) :
    ∃ a : Fin d → Fin m, minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  obtain ⟨a,ha⟩ := exists_minor b hu0
  have hm (k : Fin d → Fin m) : AnalyticAt ℂ (fun y ↦ minor b (u y) k) 0 := by
    apply analyticAt_read_det (R := fun y ↦ Matrix.of fun i j ↦ b.coord (k j) (u y i))
    intro i j
    exact ((b.coord (k j)).toContinuousLinearMap.analyticAt _).comp (analyticAt_pi_iff.mp hu i)
  refine ⟨a,ha,fun k ↦ (hm k).div (hm a) ha,?_⟩
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds ((hm a).continuousAt.eventually_ne ha)]
    with y hy hy'
  refine ⟨hy,fun v hlin hmem ↦ ?_⟩
  obtain ⟨C,_,hC⟩ := minors_from_rows b (v := v) (w := u y) (by rw [hy]; exact hmem)
  obtain ⟨j,hj⟩ := exists_minor b hlin
  rw [hC] at hj
  have hn := (mul_ne_zero_iff.mp hj).1
  exact ⟨by rw [hC]; exact mul_ne_zero hn hy',fun k ↦ by rw [hC,hC,mul_div_mul_left _ _ hn]⟩

/-- Plücker chart at the crossing for a corrected step. One pivot is valid
for every nearby punctured fibre and for *every* choice of independent rows
in that fibre. These rows need not even vary continuously. All normalized
coordinates are analytic at the origin. No value of `E` at a deleted point
and no algebraic section are prescribed. -/
theorem exists_axis_plucker {m : ℕ} (b : Basis (Fin m) ℂ W) (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : AxisLittleO A E L) :
    ∃ (u : Cn n → Fin d → W) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧ minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  obtain ⟨u,hu,hu0,_,he⟩ := germs_of_axis_littleO L hv hi hs
  obtain ⟨a,ha,hk,he'⟩ := exists_plucker_of_analytic_span b hu hu0 (he.mono fun _ h ↦ h.2.2)
  exact ⟨u,a,hu,ha,hk,he'⟩

end NormalSlices

end Higgs.Plucker.Transverse

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

namespace Corrected
open Higgs.Plucker.Transverse Higgs.Plucker.VolumeBound Deng
local notation "E₀" => chartSpace G b F.A F.q F.i₀
local notation "Ω" => Off D.boundary.divisor
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "𝓢" => Finset.Icc (0 : ℤ) (2 * width M)

/-- No regularity is required of this pointwise reference marking. -/
def reference (p : Ω) : 𝓘 :=
  (ResolvedPluckerChart.through r h D p.property Filter.univ_mem).choose

theorem reference_mem (p : Ω) : p.val ∈ (reference r h D p).domain := by
  have he : (reference r h D p).center = p.val :=
    (ResolvedPluckerChart.through r h D p.property Filter.univ_mem).choose_spec.1
  exact he ▸ (reference r h D p).mem_domain

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (g : Off D.boundary.divisor → chartSpace G b F.A F.q F.i₀ ≃ₗ[ℂ] W)
local notation "ι₀" => reference r h D

/-- Transport one ambient correction, in the reference coordinates, into
all graph charts. The value outside the indicated domain is immaterial. -/
def correction (I : 𝓘) (p : Ω) : E₀ ≃ₗ[ℂ] W := by
  classical
  exact if hi : p.val ∈ I.domain then
    (I.change (ι₀ p) hi.1 (reference_mem r h D p).1).trans (g p) else g p

omit [FiniteDimensional ℂ W] in
theorem correction_change (I J : 𝓘) {p : Ω} (hi : p.val ∈ I.domain) (hj : p.val ∈ J.domain)
    (v : E₀) : correction r h D g J p (I.change J hi.1 hj.1 v) = correction r h D g I p v := by
  rw [correction,dite_eq_left hj,correction,dite_eq_left hi,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  exact congrArg (g p) (DFunLike.congr_fun (I.change_comp J (ι₀ p) hi.1 hj.1
    (reference_mem r h D p).1) v)

omit [FiniteDimensional ℂ W] in
theorem correction_reference (p : Ω) : correction r h D g (ι₀ p) p = g p := by
  let hi := reference_mem r h D p
  have hid (v : E₀) : (ι₀ p).change (ι₀ p) hi.1 hi.1 v = v :=
    ((ι₀ p).change (ι₀ p) hi.1 hi.1).injective
      (DFunLike.congr_fun ((ι₀ p).change_comp (ι₀ p) (ι₀ p) hi.1 hi.1 hi.1) v)
  rw [correction,dite_eq_left hi]
  ext v
  rw [LinearEquiv.trans_apply,hid]

/-- Normalization in the actual graph frame, including repeated steps. -/
def localScalar (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (I : 𝓘) (p : Ω) : ℂ :=
  scalar a I.baseFlag (I.patch.flag p.val) (correction r h D g I p)

omit [FiniteDimensional ℂ W] in
/-- No compatibility of the pointwise reference choices is assumed. -/
theorem localScalar_change (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (I J : 𝓘) {p : Ω}
    (hi : p.val ∈ I.domain) (hj : p.val ∈ J.domain) :
    localScalar r h D g a I p * I.factor J p.val = localScalar r h D g a J p := by
  rw [ResolvedPluckerChart.factor,← I.steps_eq,I.detProduct_eq J _ hi hj]
  exact scalar_marked a _ (I.ranks J hi hj) (I.steps_eq.trans J.steps_eq.symm)
    (I.preserves J hi.1 hj.1).1 (I.in_graph hi) (J.in_graph hj)
    (correction_change r h D g I J hi hj)

omit [FiniteDimensional ℂ W] in
theorem hol_localScalar (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (I : 𝓘) {p : Ω} (hi : p.val ∈ I.domain)
    (hh : ∀ v (u : W →ₗ[ℂ] ℂ), HolAt (fun q ↦ u (correction r h D g I q v)) p)
    (hne : localScalar r h D g a I p ≠ 0) : HolAt (localScalar r h D g a I) p :=
  hol_scalar a (q := fun q : Ω ↦ I.patch.flag q.val) (g := correction r h D g I)
    ((I.patch.hol hi.1).comp regAt_subtype_val) (I.in_graph hi) hh hne

/-- The corrected subspaces whose limiting directions must be tested. -/
def step (k : ℤ) (p : Ω) : Submodule ℂ W :=
  (((ι₀ p).patch.flag p.val).fil k).map (g p).toLinearMap

omit [FiniteDimensional ℂ W] in
/-- The subspace tested at the boundary can be read in any local marking. -/
theorem step_eq (I : 𝓘) {p : Ω} (hi : p.val ∈ I.domain) (k : ℤ) :
    step r h D g k p = ((I.patch.flag p.val).fil k).map (correction r h D g I p).toLinearMap := by
  let e := I.change (ι₀ p) hi.1 (reference_mem r h D p).1
  have he := (I.preserves (ι₀ p) hi.1 (reference_mem r h D p).1).1
  have hc (v : E₀) : correction r h D g I p v = g p (e v) := by
    rw [correction,dite_eq_left hi]; rfl
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨e.symm v,(he k _).mp ?_,?_⟩
    · change e (e.symm v) ∈ _
      rwa [LinearEquiv.apply_symm_apply]
    · change correction r h D g I p (e.symm v) = g p v
      rw [hc,LinearEquiv.apply_symm_apply]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨e v,(he k v).mpr hv,(hc v).symm⟩


/-- Test the ambient correction in just *one fixed chart* near each point.
The chart is held fixed as `q` varies, even when `reference q` changes. -/
def Probes (p : Ω) : Prop := ∀ v (u : W →ₗ[ℂ] ℂ),
  HolAt (fun q ↦ u (correction r h D g (ι₀ p) q v)) p

/-- A length evaluated in one frame, without a gluing assumption. -/
def localLength (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (p : Ω) : ℝ :=
  ‖localScalar r h D g a (ι₀ p) p‖ * Real.sqrt ((ι₀ p).metric p.val)

omit [FiniteDimensional ℂ W] in
/-- Propagate a pivot from the reference chart to *all* charts through `p`.
The holomorphic identity is an identity of germs, not just of values at `p`. -/
theorem propagate (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (p : Ω) (hh : Probes r h D g p)
    (hn : localScalar r h D g a (ι₀ p) p ≠ 0) (I : 𝓘) (hi : p.val ∈ I.domain) :
    HolAt (localScalar r h D g a I) p ∧ localScalar r h D g a I p ≠ 0 ∧
      localLength r h D g a p = ‖localScalar r h D g a I p‖ * Real.sqrt (I.metric p.val) := by
  have hp := reference_mem r h D p
  have he := localScalar_change r h D g a (ι₀ p) I hp hi
  refine ⟨?_,he ▸ mul_ne_zero hn ((ι₀ p).factor_ne I hp hi),?_⟩
  · have hf : HolAt (fun q : Ω ↦ (ι₀ p).factor I q.val) p :=
      ((ι₀ p).hol_factor I ⟨hp,hi⟩).comp regAt_subtype_val
    apply ((hol_localScalar r h D g a (ι₀ p) hp hh hn).mul hf).congr
    filter_upwards [((ι₀ p).open_domain.preimage continuous_subtype_val).eventually_mem
      (show p ∈ Subtype.val ⁻¹' (ι₀ p).domain from hp),
      (I.open_domain.preimage continuous_subtype_val).eventually_mem
      (show p ∈ Subtype.val ⁻¹' I.domain from hi)] with q hq hq'
    exact localScalar_change r h D g a (ι₀ p) I hq hq'
  · rw [localLength,(ι₀ p).metric_glue I hp hi,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _),← he,norm_mul,mul_assoc]

/-- The ambient estimates and step ranks are measured at the reference
marking only. In particular no determinant, minor or coefficient occurs. -/
def Control (d : ℤ → ℕ) (K : Ω → ℝ) (p : Ω) : Prop :=
  (∀ k ∈ 𝓢, stepRank ((ι₀ p).patch.flag p.val) k = d k) ∧ 1 ≤ K p ∧
  ∀ v, hlen ((ι₀ p).patch.flag p.val) v ≤ K p * ‖g p v‖ ∧
    ‖g p v‖ ≤ K p * hlen ((ι₀ p).patch.flag p.val) v

/-- The limit-span hypothesis is used only once, at the given centre. The
same rows apply to every nearby point in every graph chart. -/
theorem common_rows {y : D.Z.ratPt} {d : ℤ → ℕ} {K : Ω → ℝ}
    (hd : ∀ k ∈ 𝓢, finrank ℂ (limitSpan (punct D.boundary.divisor y) (step r h D g k)) ≤ d k)
    (hg : ∀ᶠ p in punct D.boundary.divisor y, Control r h D g d K p ∧ Probes r h D g p) :
    ∃ (a : ℤ → ℕ → W →ₗ[ℂ] ℂ) (C : ℝ), 0 < C ∧ ∀ᶠ p in punct D.boundary.divisor y,
      (∀ I : 𝓘, p.val ∈ I.domain → HolAt (localScalar r h D g a I) p ∧
        localScalar r h D g a I p ≠ 0 ∧
        localLength r h D g a p = ‖localScalar r h D g a I p‖ * Real.sqrt (I.metric p.val)) ∧
      1 ≤ K p ∧ localLength r h D g a p ≤ C * K p ^ (∑ k ∈ 𝓢, d k) ∧
      (localLength r h D g a p)⁻¹ ≤ C * K p ^ (∑ k ∈ 𝓢, d k) := by
  obtain ⟨a,B,hB,ha⟩ := exists_uniform_rows (E := step r h D g) hd
  let e := ∑ k ∈ 𝓢, d k
  let A := Real.sqrt (∏ k ∈ 𝓢, ((d k).factorial : ℝ))
  have hA : 0 < A := Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨a,A * B ^ e,mul_pos hA (pow_pos hB e),?_⟩
  filter_upwards [hg,ha] with p hp hu
  obtain ⟨⟨hr,hk,hv⟩,hh⟩ := hp
  have hb := (ι₀ p).in_graph (reference_mem r h D p)
  have hs := scalar_bounds a (g p) hb (r := d) hr hB (zero_le_one.trans hk) hv
    (fun k ht v hm ↦ hu k ht _ ⟨v,hm,rfl⟩)
  have hn : localScalar r h D g a (ι₀ p) p ≠ 0 := by
    rw [localScalar,correction_reference]; exact hs.1
  refine ⟨propagate r h D g a p hh hn,hk,?_⟩
  rw [localLength,localScalar,correction_reference]
  simpa only [Higgs.Plucker.Transverse.length,ResolvedPluckerChart.metric,
    (ι₀ p).steps_eq,A,e,mul_pow,← mul_assoc] using hs.2

/-- Actual local coefficients, in the shape used by a power gauge on the
Griffiths cocycle. Slow growth of the *ambient* comparison is required at
all nearby boundary centres. It is not inferred from growth at `y` alone.
No algebraic sections, trivializations of the determinant or transition
identities for putative coefficients are inputs. -/
theorem exists_punctured_power {y : D.Z.ratPt} {d : ℤ → ℕ} {K : Ω → ℝ}
    (hd : ∀ k ∈ 𝓢, finrank ℂ (limitSpan (punct D.boundary.divisor y) (step r h D g k)) ≤ d k)
    (hg : ∀ᶠ p in punct D.boundary.divisor y, Control r h D g d K p ∧ Probes r h D g p)
    (hs : ∀ᶠ z in 𝓝 y, z.val.support ∈ D.boundary.divisor → ∀ b : Equation D.boundary.divisor z,
      Slow (punct D.boundary.divisor z) (fun p ↦ b.radius p.val) K) (N : ℕ) :
    ∃ (U : Set D.Z.ratPt) (c : 𝓘 → Ω → ℂ) (l : Ω → ℝ), IsOpen U ∧ y ∈ U ∧
      (∀ I p, p.val ∈ U → p.val ∈ I.domain → HolAt (c I) p ∧ c I p ≠ 0 ∧
        l p = ‖c I p‖ * Real.sqrt (I.metric p.val) ^ N) ∧
      (∀ I J p, p.val ∈ U → p.val ∈ I.domain → p.val ∈ J.domain →
        c I p * I.factor J p.val ^ N = c J p) ∧
      ∀ z ∈ U, z.val.support ∈ D.boundary.divisor → ∀ b : Equation D.boundary.divisor z,
        Slow (punct D.boundary.divisor z) (fun p ↦ b.radius p.val) l ∧
        ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punct D.boundary.divisor z,
          (l p)⁻¹ ≤ B * b.radius p.val ^ (-α) := by
  obtain ⟨a,C,hC,ha⟩ := common_rows r h D g hd hg
  rw [punct,Deng.away,eventually_comap,eventually_nhdsWithin_iff] at ha
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp (inter_mem hs ha)
  have hp (p : Ω) (hu : p.val ∈ U) := (hU hu).2 p.property p rfl
  let f := localLength r h D g a
  refine ⟨U,fun I p ↦ localScalar r h D g a I p ^ N,fun p ↦ f p ^ N,ho,hy,?_,?_,?_⟩
  · intro I p hu hi
    obtain ⟨hh,hn,he⟩ := (hp p hu).1 I hi
    refine ⟨hh.pow N,pow_ne_zero _ hn,?_⟩
    simp only [f,he,mul_pow,norm_pow]
  · intro I J p _ hi hj
    rw [← mul_pow,localScalar_change r h D g a I J hi hj]
  intro z hz hz' b
  have hr := (punct_val _ _).eventually (b.pos D.boundary.crossings.isClosed)
  have he := punct_mem D.boundary.divisor (ho.mem_nhds hz)
  have hk := he.mono fun p hu ↦ (hp p hu).2.1
  have hslow := (hU hz).1 hz' b
  have hf (p : Ω) : 0 ≤ f p := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  let e := (∑ k ∈ 𝓢, d k) * N
  have hupper : Slow (punct D.boundary.divisor z) (fun p ↦ b.radius p.val) (fun p ↦ f p ^ N) := by
    apply slow_of_power_bound (d := e) hr hk hslow (pow_pos hC N)
    filter_upwards [he] with p hu
    rw [show e = (∑ k ∈ 𝓢, d k) * N from rfl,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (hf p) (hp p hu).2.2.1 N
  have hlower : Slow (punct D.boundary.divisor z) (fun p ↦ b.radius p.val) (fun p ↦ (f p ^ N)⁻¹) := by
    apply slow_of_power_bound (d := e) hr hk hslow (pow_pos hC N)
    filter_upwards [he] with p hu
    rw [show e = (∑ k ∈ 𝓢, d k) * N from rfl,pow_mul,← mul_pow,← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hf p)) (hp p hu).2.2.2 N
  obtain ⟨B,hB,hb⟩ := hlower (1/2) (by norm_num)
  exact ⟨hupper,1/2,B,by norm_num,hB,hb⟩

end Corrected

section BranchColumns
open Higgs.Plucker.Transverse
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (a : W ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

omit [FiniteDimensional ℂ W] in
/-- The two lifts can use different sheets and two different gauges. Equality
in the anchored fibre is sufficient for the corrected steps to agree. -/
theorem marked_step_iff_of_coord {y z : r.V} (he : r.v y = r.v z) {u v : W}
    (hc : r.coord ⟨y,rfl⟩ (a u) = r.coord ⟨z,rfl⟩ (a v)) (p : ℤ) :
    u ∈ r.markedFil h a y p ↔ v ∈ r.markedFil h a z p := by
  rw [r.coord_eq rfl he] at hc
  have hy := (r.coord_matches h ⟨y,he⟩).step p (a u)
  have hz := (r.coord_matches h ⟨z,rfl⟩).step p (a v)
  rw [hc] at hy
  exact hy.symm.trans hz

/-- A local analytic branch of a marked horizontal flag supplies columns in
*another*, possibly discontinuous, choice of coordinates. The change of
filtration is proved from the genuine descended frame, not postulated. -/
theorem hasColumns_of_marked_branch {N : Model W} {Q q : Cn n → Flag N} {p : ℤ}
    {σ τ : Cn n → r.V} {z : Cn n → Cn n} {x : Cn n} {d : ℕ}
    {g k : Cn n → W ≃ₗ[ℂ] W} (hz : AnalyticAt ℂ z x)
    (hq : Horizontal (fun w ↦ (Q w).fil) (z x)) (hr : stepRank (Q (z x)) p = d)
    (hg : ∀ v : Cn n → W, AnalyticAt ℂ v x → AnalyticAt ℂ (fun w ↦ (g w).symm (v w)) x)
    (he : ∀ᶠ w in 𝓝 x, r.v (σ (z w)) = r.v (τ w) ∧
      (Q (z w)).fil = r.markedFil h a (σ (z w)) ∧ (q w).fil = r.markedFil h a (τ w) ∧
      (g w).trans (a.trans (r.coord ⟨σ (z w),rfl⟩)) =
        (k w).trans (a.trans (r.coord ⟨τ w,rfl⟩))) :
    HasColumns (fun w ↦ ((q w).fil p).map (k w).symm.toLinearMap) d x := by
  apply hasColumns_of_graph (g := fun w ↦ (g w).symm) hz hq hr hg
  filter_upwards [he] with w hw v hv
  obtain ⟨hπ,hQ,hq',heq⟩ := hw
  rw [hQ] at hv
  rw [hq']
  have hc := DFunLike.congr_fun heq ((g w).symm v)
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at hc
  exact ⟨_,(r.marked_step_iff_of_coord h a hπ hc p).mp hv,(k w).symm_apply_apply _⟩

end BranchColumns
end SelectedFrame.Restriction

/-! ### Thin samples for comparing a prescribed algebraic system

In a smooth chart the rows of each algebraic block can be tested on a
uniqueness set for scalar holomorphic germs. In particular one may sample
each of many complex lines only on a sequence tending to the centre. The
chosen lines and sequences can differ between jumps. Raw section evaluations
need not be continuous: one local frame of the inverse line makes all the
cross-products holomorphic, even at a common zero of the sections.
-/

namespace Higgs.Plucker
open Metric
variable {n : ℕ} {x : Cn n} {S : Set (Cn n)}

/-- Uniqueness for scalar germs, with no assertion about algebraic sections. -/
def DeterminesGerm (x : Cn n) (S : Set (Cn n)) : Prop :=
  ∀ {f g : Cn n → ℂ}, AnalyticAt ℂ f x → AnalyticAt ℂ g x →
    (∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) → f =ᶠ[𝓝 x] g

/-- The sampled directions need only be dense in some nonempty open patch.
There is no prescribed rate or common sequence of nonzero parameters. -/
def RadialSamples (x : Cn n) (S : Set (Cn n)) : Prop :=
  (interior (closure {v : Cn n | ∃ᶠ t in 𝓝[≠] (0 : ℂ), x + t • v ∈ S})).Nonempty

theorem RadialSamples.determines (hs : RadialSamples x S) : DeterminesGerm x S := by
  intro f g hf hg he
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and he))
  have hfa : AnalyticOnNhd ℂ f (ball x r) := fun _ hy ↦ (hb hy).1
  have hga : AnalyticOnNhd ℂ g (ball x r) := fun _ hy ↦ (hb hy).2.1
  obtain ⟨v,hv⟩ := hs
  have ht : Tendsto (fun t : ℂ ↦ x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [Pi.add_apply,id_eq,zero_smul,add_zero] using
      ((show Continuous (fun t : ℂ ↦ x + t • v) by fun_prop).continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  obtain ⟨c,hc,hcv⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (ball_mem_nhds x hr))).exists
  have hcn : c ≠ 0 := hc
  have ho : Continuous (fun w : Cn n ↦ x + c • w) := by fun_prop
  have hline (w : Cn n) (hw : x + c • w ∈ ball x r)
      (hws : ∃ᶠ t in 𝓝[≠] (0 : ℂ), x + t • w ∈ S) : f (x + c • w) = g (x + c • w) := by
    let l := fun t : ℂ ↦ x + t • w
    have hl (t : ℂ) : AnalyticAt ℂ l t := analyticAt_const.fun_add
      (analyticAt_id.fun_smul analyticAt_const)
    have hm : Set.MapsTo l (closedBall 0 ‖c‖) (ball x r) := by
      intro t ht'
      simp only [mem_closedBall,dist_zero_right] at ht'
      simp only [l,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul] at hw ⊢
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)) hw
    have hfl : AnalyticOnNhd ℂ (f ∘ l) (closedBall 0 ‖c‖) :=
      fun t ht' ↦ (hfa _ (hm ht')).comp (hl t)
    have hgl : AnalyticOnNhd ℂ (g ∘ l) (closedBall 0 ‖c‖) :=
      fun t ht' ↦ (hga _ (hm ht')).comp (hl t)
    have h0 : (0 : ℂ) ∈ closedBall 0 ‖c‖ := mem_closedBall_self (norm_nonneg _)
    apply hfl.eqOn_of_preconnected_of_frequently_eq hgl (convex_closedBall _ _).isPreconnected h0
      _ (show c ∈ closedBall 0 ‖c‖ by simp)
    have hh : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ closedBall 0 ‖c‖ :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) (norm_pos_iff.mpr hcn))
    exact (hws.and_eventually hh).mono fun t h ↦ (hb (hm h.2)).2.2 h.1
  have hv' : ∀ᶠ w in 𝓝 v, f (x + c • w) = g (x + c • w) := by
    have hu := ho.continuousAt.eventually (isOpen_ball.eventually_mem hcv)
    filter_upwards [mem_interior_iff_mem_nhds.mp hv,hu] with w hw hbw
    by_contra hne
    have hn := ((hfa _ hbw).continuousAt.sub (hga _ hbw).continuousAt).eventually_ne
      (sub_ne_zero.mpr hne)
    obtain ⟨d,hd,hbd,hnd⟩ := ((mem_closure_iff_frequently.mp hw).and_eventually
      (ho.continuousAt.eventually ((isOpen_ball.eventually_mem hbw).and hn))).exists
    exact hnd (sub_eq_zero.mpr (hline d hbd hd))
  have hinv : Tendsto (fun y : Cn n ↦ c⁻¹ • (y - x)) (𝓝 (x + c • v)) (𝓝 v) := by
    simpa only [Pi.sub_apply,id_eq,add_sub_cancel_left,inv_smul_smul₀ hcn] using
      (show Continuous (fun y : Cn n ↦ c⁻¹ • (y - x)) by fun_prop).tendsto (x + c • v)
  have hp : f =ᶠ[𝓝 (x + c • v)] g := by
    filter_upwards [hinv.eventually hv'] with y hy
    simpa only [smul_inv_smul₀ hcn,add_sub_cancel] using hy
  exact (isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun _ hy ↦
    hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_ball _ _).isPreconnected hcv hp hy

/-- A determining set must meet every neighbourhood, including in dimension zero. -/
theorem DeterminesGerm.frequently (hs : DeterminesGerm x S) : ∃ᶠ y in 𝓝 x, y ∈ S := by
  intro h
  have he : (fun _ : Cn n ↦ (0 : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 1 :=
    hs analyticAt_const analyticAt_const (h.mono fun _ hn hy ↦ (hn hy).elim)
  exact zero_ne_one he.eq_of_nhds

private theorem dense_ne_of_analytic {f : Cn n → ℂ} (hf : AnalyticAt ℂ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) : ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, f z ≠ 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ f (ball x r) := fun _ hy ↦ hb hy
  filter_upwards [ball_mem_nhds x hr] with y hy h
  have he : f =ᶠ[𝓝 y] fun _ ↦ 0 := h.mono fun _ hz ↦ not_not.mp hz
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
    (convex_ball _ _).isPreconnected hy he
  exact hn ((isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun _ hz hne ↦ hne (hh hz))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} {M : Model V} {B : Flag M} {p : ℤ} {Z : Scheme.{0}}
    {t : Cn n → Z.pt ℂ} {q : Cn n → Flag M}

/-- Propagate the relation test for one step. Local rescaling by the same unit
for all sections lets us continue the cross-products through the base locus.
The algebraic pivot is proved nonzero on a dense open set, not at the centre. -/
theorem Block.dense_ker_of_determines (A : Block Z (stepRank B p) m) (b : Basis (Fin m) ℂ V)
    (hp : p ∈ M.steps) (ht : HolAt t x) (hq : HolAt q x) (hh : q x ∈ B.hood)
    (hs : DeterminesGerm x {y | (A.specialize b (t y)).ker ≤ ((q y).fil p).dualAnnihilator}) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, (A.specialize b (t z)).ker ≤ ((q z).fil p).dualAnnihilator := by
  obtain ⟨u,hu⟩ := A.line⁻¹.exists_frame' (t x).support
  let g (k) (y : Cn n) := (t y).eval (A.detSection k) * (t y).eval u.val
  let f (k) (y : Cn n) := minor b (graphFrame B (q y) p) k
  have hg (k) : AnalyticAt ℂ (g k) x := by
    have hu' := (A.reg k _).mul hu
    rw [mul_inv_cancel] at hu'
    apply (hu'.scheme.holAt_eval.comp ht).analyticAt.congr
    exact Eventually.of_forall fun y ↦ map_mul (t y).eval _ _
  have hf (k) : AnalyticAt ℂ (f k) x := ((hol_graph_minor hh hp b k).comp hq).analyticAt
  have hunit (y) : (t y).eval u.val ≠ 0 := (u.isUnit.map (t y).eval).ne_zero
  obtain ⟨a,ha⟩ := exists_minor b (graphFrame_basis hh p).1
  have hwa : ∀ᶠ y in 𝓝 x, f a y ≠ 0 := (hf a).continuousAt.eventually_ne ha
  have hw : ∀ᶠ y in 𝓝 x, q y ∈ B.hood := hq.continuousAt.eventually
    (B.open_hood.eventually_mem hh)
  have he : ∀ᶠ y in 𝓝 x, ∀ k, g k y * f a y = g a y * f k y := by
    apply eventually_all.mpr
    intro k
    apply hs ((hg k).fun_mul (hf a)) ((hg a).fun_mul (hf k))
    filter_upwards [hw] with y hy hker
    have hrow := ((A.ker_le_iff b (t y) (stepRank_eq hy p)).mp hker).2
    obtain ⟨d,hd⟩ := A.eval_graph hy hrow
    simp only [g,f,hd]; ring
  have hn : ∃ᶠ y in 𝓝 x, g a y ≠ 0 := by
    refine (hs.frequently.and_eventually (hw.and (hwa.and he))).mono ?_
    rintro y ⟨hker,hy,hay,hey⟩ h0
    obtain ⟨k,hk⟩ := A.exists_ne (x := t y) ((A.ker_le_iff b (t y) (stepRank_eq hy p)).mp hker).1
    have hnk : g k y ≠ 0 := mul_ne_zero hk (hunit y)
    exact mul_ne_zero hnk hay ((hey k).trans (by rw [h0,zero_mul]))
  filter_upwards [dense_ne_of_analytic (hg a) hn,(hw.and (hwa.and he)).eventually_nhds]
    with y hy hny
  refine (hy.and_eventually hny).mono ?_
  rintro z ⟨hnz,hz,haz,hez⟩
  have hne : (t z).eval (A.detSection a) ≠ 0 := (mul_ne_zero_iff.mp hnz).1
  rw [A.ker_le_iff b (t z) (stepRank_eq hz p)]
  refine ⟨(A.generates_iff_exists_ne _).mpr ⟨a,hne⟩,
    A.liesIn_of_eval_graph hz hne (div_ne_zero hne haz) ?_⟩
  intro k
  rw [div_mul_eq_mul_div,eq_div_iff haz]
  apply mul_right_cancel₀ (hunit z)
  change (t z).eval (A.detSection k) * f a z * _ = (t z).eval (A.detSection a) * f k z * _
  rw [mul_right_comm _ (f a z),mul_right_comm _ (f k z)]
  exact hez k

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

variable {m : ℕ} {i : J.obj.ratPt} {u : P.T.ratPt} {T : SchFT ℂ} {j : P.O ⟶ T}

/-- The thin tests are performed on the original selected sheet, without
postulating a lift on the quotient. Even the chart can vary with the jump. -/
theorem dense_ker_of_chart_samples (hi : F.B.obj u ∈ F.A i)
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hs : ∀ p, ∃ (n : ℕ) (e : Analytic.Chart P.T.ratPt (Cn n)), u ∈ e.source ∧
      DeterminesGerm (e u) {z |
        ((A.block p).specialize b (j.pt (F.B.base (e.symm z))).val).ker ≤
          ((F.q i (F.B.obj (e.symm z))).fil p.val).dualAnnihilator}) :
    ∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
      ((A.block p).specialize b (j.pt (F.B.base w)).val).ker ≤
        ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator} := by
  intro p
  obtain ⟨n,e,he,hd⟩ := hs p
  let t := fun z ↦ (j.pt (F.B.base (e.symm z))).val
  let q := fun z ↦ F.q i (F.B.obj (e.symm z))
  have hc := e.symm_regAt (e.map_source he)
  have ht : HolAt t (e u) := by
    unfold t
    rw [F.base]
    exact regAt_subtype_val.comp ((j.regAt_pt _).comp ((P.g.regAt_pt _).comp hc))
  have hq : HolAt q (e u) := by
    have hf : HolAt (F.q i) (F.B.obj (e.symm (e u))) := by
      rw [e.left_inv he,F.eq]
      exact ((L (f.pt i)).hol_extend (F.sub i hi)).comp (f.regAt_pt _)
    have ho : HolAt F.B.obj (e.symm (e u)) := by
      rw [F.obj]
      exact P.v.regAt_pt _
    exact (hf.comp ho).comp hc
  have hh : q (e u) ∈ (F.q i (F.B.obj u)).hood := by
    unfold q
    rw [e.left_inv he]
    exact Flag.mem_hood _
  have hker := (A.block p).dense_ker_of_determines b (Finset.mem_filter.mp p.property).1
    ht hq hh hd
  filter_upwards [(e.regAt he).continuousAt.eventually hker,e.open_source.eventually_mem he]
    with v hv hev
  apply mem_closure_iff_frequently.mpr
  have hv' : Tendsto e.symm (𝓝 (e v)) (𝓝 v) := by
    simpa only [e.left_inv hev] using (e.symm_regAt (e.map_source hev)).continuousAt.tendsto
  exact hv'.frequently hv

/-- Recovery of the actual Plücker ratios from line samples, including analytic
continuation across the possible base locus. Neither generation at the centre
nor simultaneous agreement at any sampled point is required. -/
theorem exists_plucker_pivot_of_radial_samples (hi : F.B.obj u ∈ F.A i)
    (A : System T.X (F.q i (F.B.obj u)) m) (b : Basis (Fin m) ℂ V)
    (hs : ∀ p, ∃ (n : ℕ) (e : Analytic.Chart P.T.ratPt (Cn n)), u ∈ e.source ∧
      RadialSamples (e u) {z |
        ((A.block p).specialize b (j.pt (F.B.base (e.symm z))).val).ker ≤
          ((F.q i (F.B.obj (e.symm z))).fil p.val).dualAnnihilator}) :
    ∃ (D : PeriodData F.period (F.B.base u) (F.q i (F.B.obj u)))
        (U : Set P.O.ratPt) (a : System.Index (F.q i (F.B.obj u)) m),
      IsOpen U ∧ F.B.base u ∈ U ∧ U ⊆ D.W ∧
      IsOpen {z ∈ U | (j.pt z).val.eval (A.sectionAt a) ≠ 0} ∧
      U ⊆ closure {z ∈ U | (j.pt z).val.eval (A.sectionAt a) ≠ 0} ∧
      ∀ y ∈ U, D.coordinate b y a ≠ 0 ∧ ∀ k,
        (j.pt y).val.eval (A.sectionAt k) = (j.pt y).val.eval (A.sectionAt a) *
          (D.coordinate b y k / D.coordinate b y a) ∧
        HolAt (fun z ↦ D.coordinate b z k / D.coordinate b z a) y := by
  apply F.exists_plucker_pivot_of_dense_ker hi A b
  apply F.dense_ker_of_chart_samples hi A b
  intro p
  obtain ⟨n,e,he,hd⟩ := hs p
  exact ⟨n,e,he,hd.determines⟩

end SelectedFrame

namespace Higgs.Plucker.Transverse
open Metric Asymptotics MeasureTheory
open scoped Real Interval
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {n d : ℕ} {E : Cn n → Submodule ℂ W} {x : Cn n} {A : Finset (Fin n)}

/-! ### Detecting removability on sampling sets for each face

For each deleted axis it suffices to have arbitrarily nearby regular points
where the good normal slices determine a scalar analytic germ. Even an open
patch of such slices need not be available: radial samples suffice. The
Cauchy integral is analytic across that face, and the identity theorem
propagates agreement with the column on the connected punctured box.
We never analytically continue an inequality or an inverse matrix bound.
-/

private theorem analytic_circle_parameter {r : ℝ} (hr : 0 < r)
    {G : Cn n × ℂ → W} (ha : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) r, AnalyticAt ℂ G (y,z)) :
    AnalyticAt ℂ (fun y ↦ ∮ z in C(0, r), G (y,z)) x := by
  let := FiniteDimensional.complete ℂ W
  let c := circleMap 0 r
  let a := deriv c
  let F (y : Cn n) (t : ℝ) := a t • G (y, c t)
  let D (y : Cn n) (t : ℝ) := a t •
    (fderiv ℂ G (y, c t)).comp (ContinuousLinearMap.inl ℂ (Cn n) ℂ)
  have hc : Continuous c := continuous_circleMap _ _
  have hca : Continuous a := by
    simp only [a,c,funext (deriv_circleMap 0 r)]
    exact hc.mul continuous_const
  have hs (t : ℝ) : c t ∈ sphere (0 : ℂ) r := circleMap_mem_sphere _ hr.le _
  apply analyticAt_of_lines
  filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
  obtain ⟨ε,hε,hb⟩ := nhds_basis_closedBall.eventually_iff.mp hy
  have hF (v) (hv : v ∈ closedBall y ε) : Continuous (F v) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact hca.continuousAt.smul ((hb hv _ (hs t)).continuousAt.comp (x := t) (f := fun s ↦ (v, c s))
      (continuous_const.prodMk hc).continuousAt)
  have hD (p : Cn n × ℝ) (hp : p.1 ∈ closedBall y ε) :
      ContinuousAt (fun q : Cn n × ℝ ↦ D q.1 q.2) p := by
    have h := (hb hp _ (hs p.2)).fderiv.continuousAt.comp (x := p) (f := fun q : Cn n × ℝ ↦ (q.1,c q.2))
      (continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt
    exact (hca.comp continuous_snd).continuousAt.smul (h.clm_comp continuousAt_const)
  have hDy : Continuous (D y) := continuous_iff_continuousAt.mpr fun t ↦
    (hD (y,t) (mem_closedBall_self hε.le)).comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall y ε).prod (isCompact_uIcc (a := (0:ℝ))
    (b := 2 * Real.pi))).exists_bound_of_continuousOn
      (f := fun p ↦ D p.1 p.2) (fun p hp ↦ (hD p hp.1).continuousWithinAt)
  have hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 2 * Real.pi) (F := F) (F' := D) (bound := fun _ ↦ C)
    (closedBall_mem_nhds y hε)
    ((eventually_mem_set.mpr (closedBall_mem_nhds y hε)).mono fun v hv ↦
      (hF v hv).aestronglyMeasurable)
    ((hF y (mem_closedBall_self hε.le)).intervalIntegrable _ _)
    hDy.aestronglyMeasurable
    (Eventually.of_forall fun t ht v hv ↦ hC (v,t) ⟨hv,Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ v hv ↦ (((hb hv _ (hs t)).differentiableAt.hasFDerivAt.comp v
      (hasFDerivAt_prodMk_left v (c t))).const_smul (a t)))
  exact ⟨hd.continuousAt,fun v ↦ hd.differentiableAt.lineDifferentiableAt⟩

private theorem connected_regular_ball {r : ℝ} (hr : 0 < r) (A : Finset (Fin n)) :
    _root_.IsPreconnected (ball 0 r ∩ regularAxes A) := by
  let D (i : Fin n) := if i ∈ A then punctured r else ball (0 : ℂ) r
  have he : ball 0 r ∩ regularAxes A = Set.univ.pi D := by
    ext y
    simp only [Set.mem_inter_iff,mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    constructor
    · rintro ⟨hy,hy'⟩ i _
      unfold D
      split
      · exact ⟨Finset.prod_ne_zero_iff.mp hy' i ‹_›, hy i⟩
      · simpa only [mem_ball,dist_zero_right] using hy i
    · intro hy
      constructor
      · intro i
        have hm := hy i (Set.mem_univ i)
        unfold D at hm
        split at hm
        · exact hm.2
        · simpa only [mem_ball,dist_zero_right] using hm
      · apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have hm := hy i (Set.mem_univ i)
        rw [show D i = punctured r by simp [D,hi] ] at hm
        exact hm.1
  rw [he]
  apply isPreconnected_univ_pi
  intro i
  unfold D
  split
  · let : PathConnectedSpace (punctured r) := Disc.pathConnected hr
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · exact (convex_ball _ _).isPreconnected

private theorem vector_eq_of_determines {S : Set (Cn n)} (hs : DeterminesGerm x S)
    {f g : Cn n → W} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) : f =ᶠ[𝓝 x] g := by
  let b := Module.finBasis ℂ W
  have hh (i) : (fun y ↦ b.coord i (f y)) =ᶠ[𝓝 x] fun y ↦ b.coord i (g y) := by
    apply hs (((b.coord i).toContinuousLinearMap.analyticAt _).comp hf)
      (((b.coord i).toContinuousLinearMap.analyticAt _).comp hg)
    exact he.mono fun y hy h ↦ congrArg (b.coord i) (hy h)
  filter_upwards [eventually_all.mpr hh] with y hy using b.ext_elem hy

private def axisCauchy (i : Fin n) (r : ℝ) (f : Cn n → W) (y : Cn n) : W :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(0, r), (z - y i)⁻¹ • f (Function.update y i z)

private theorem analytic_axisCauchy {r : ℝ} (hr : 0 < r) {f : Cn n → W}
    (ha : AnalyticOnNhd ℂ f (closedBall 0 r ∩ regularAxes A)) (i : Fin n)
    {y : Cn n} (hy : y ∈ ball 0 r ∩ regularAxes A) {w : ℂ} (hw : ‖w‖ < r) :
    AnalyticAt ℂ (axisCauchy i r f) (Function.update y i w) := by
  let x := Function.update y i w
  let G (p : Cn n × ℂ) := (p.2 - p.1 i)⁻¹ • f (Function.update p.1 i p.2)
  have ho : IsOpen (regularAxes A) := isOpen_ne_fun (by fun_prop) continuous_const
  have hc : Continuous (fun t : Cn n ↦ Function.update t i (y i)) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact continuous_apply _
  have hm : Function.update x i (y i) ∈ ball 0 r ∩ regularAxes A := by
    simpa only [x,Function.update_idem,Function.update_eq_self] using hy
  have hn : ‖x i‖ < r := by simpa only [x,Function.update_self] using hw
  apply AnalyticAt.fun_smul analyticAt_const
  apply analytic_circle_parameter (G := G) hr
  filter_upwards [hc.continuousAt.eventually ((isOpen_ball.inter ho).eventually_mem hm),
    (continuous_apply i).continuousAt.norm.eventually (gt_mem_nhds hn)] with t ht htn z hz
  have hz' : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
  have hm' := update_in_box hr (ball_subset_closedBall ht.1) ht.2 i
    (norm_pos_iff.mp (hz'.symm ▸ hr)) hz'.le
  rw [Function.update_idem] at hm'
  have ht' (k : Fin n) : AnalyticAt ℂ (fun p : Cn n × ℂ ↦ p.1 k) (t,z) :=
    analyticAt_pi_iff.mp (show AnalyticAt ℂ (fun p : Cn n × ℂ ↦ fun j ↦ p.1 j) (t,z) from
      analyticAt_fst) k
  have hU : AnalyticAt ℂ (fun p : Cn n × ℂ ↦ Function.update p.1 i p.2) (t,z) := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact analyticAt_snd
    · simp only [Function.update_of_ne h]; exact ht' j
  have hne : z ≠ t i := by
    intro he
    have hlt : ‖t i‖ < r := htn
    rw [← he,hz'] at hlt
    exact lt_irrefl _ hlt
  exact ((analyticAt_snd.fun_sub (ht' i)).fun_inv (sub_ne_zero.mpr hne)).fun_smul
    ((ha _ hm').comp (x := (t,z)) (f := fun p : Cn n × ℂ ↦ Function.update p.1 i p.2) hU)

private theorem axisCauchy_eq {r : ℝ} (hr : 0 < r) {f : Cn n → W}
    (ha : AnalyticOnNhd ℂ f (closedBall 0 r ∩ regularAxes A)) {i : Fin n} (hi : i ∈ A)
    {y : Cn n} (hy : y ∈ ball 0 r ∩ regularAxes A)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ * ‖f (Function.update y i z)‖ ≤ δ) :
    axisCauchy i r f y = f y := by
  let := FiniteDimensional.complete ℂ W
  have hw : y i ∈ ball (0 : ℂ) r := by
    rw [mem_ball,dist_zero_right]
    exact (norm_le_pi_norm y i).trans_lt (by simpa only [mem_ball,dist_zero_right] using hy.1)
  have hd (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ r) :
      DifferentiableAt ℂ (fun t ↦ f (Function.update y i t)) z := by
    apply (ha _ (update_in_box hr (ball_subset_closedBall hy.1) hy.2 i hz hz')).differentiableAt.comp z
    apply differentiableAt_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j; simp only [Function.update_self]; exact differentiableAt_id
    · simp only [Function.update_of_ne hj]; exact differentiableAt_const _
  obtain ⟨g,hg,he⟩ := punctured_disc_fill hr hd hs
  have hh := hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  rw [he _ (Finset.prod_ne_zero_iff.mp hy.2 i hi),Function.update_eq_self] at hh
  refine Eq.trans ?_ hh
  unfold axisCauchy
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hz' : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
  exact congrArg (fun a : W ↦ (z - y i)⁻¹ • a) (he z (norm_pos_iff.mp (hz'.symm ▸ hr))).symm

/-- A different determining family of slices may be used for each coordinate. -/
def SampledAxes (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ i ∈ A, ∃ᶠ x in 𝓝[regularAxes A] (0 : Cn n), DeterminesGerm x
    {y | ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v ∈ E (Function.update y i z),
      ‖z‖ * ‖v‖ ≤ δ * ‖L v‖}

/-- A geometric source of samples. One may, for instance, use
`RadialSamples.determines` in the punctured chart. Only the *individual*
normal limit spans in the sampled families are tested against L. -/
theorem sampledAxes_of_slice_limitSpan (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hs : ∀ i ∈ A, ∃ᶠ x in 𝓝[regularAxes A] (0 : Cn n), DeterminesGerm x
      {y | ∀ v ∈ limitSpan (𝓝[≠] (0 : ℂ)) (fun z ↦ E (Function.update y i z)),
        L v = 0 → v = 0}) : SampledAxes A E L := by
  intro i hi
  apply (hs i hi).mono
  intro x hx f g hf hg he
  exact hx hf hg (he.mono fun _ h hy ↦ h (normal_littleO_of_limitSpan L hy))

private theorem bounded_of_samples (L : W →ₗ[ℂ] (Fin d → ℂ)) (hs : SampledAxes A E L)
    {f : Cn n → W} (ha : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ f y)
    (hf : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), f y ∈ E y ∧ ‖L (f y)‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ‖f y‖ ≤ C := by
  apply bounded_of_axis_littleO ha
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    (eventually_nhdsWithin_iff.mp (ha.and hf))
  have ha' : AnalyticOnNhd ℂ f (closedBall 0 r ∩ regularAxes A) := fun _ h ↦ (hb h.1 h.2).1
  let U := ball (0 : Cn n) r ∩ regularAxes A
  have ho : IsOpen U := isOpen_ball.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hU : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), y ∈ U :=
    (show ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), y ∈ ball 0 r from
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)).and eventually_mem_nhdsWithin
  have hu : AnalyticOnNhd ℂ f U := fun _ h ↦ ha' _ ⟨ball_subset_closedBall h.1,h.2⟩
  apply (Finset.eventually_all A).mpr
  intro i hi
  have hc : AnalyticOnNhd ℂ (axisCauchy i r f) U := by
    intro y hy
    have hn : ‖y i‖ < r := (norm_le_pi_norm y i).trans_lt (by
      simpa only [mem_ball,dist_zero_right] using hy.1)
    simpa only [Function.update_eq_self] using analytic_axisCauchy hr ha' i hy hn
  obtain ⟨x,hx,hx'⟩ := ((hs i hi).and_eventually hU).exists
  have he : Set.EqOn (axisCauchy i r f) f U := by
    apply hc.eqOn_of_preconnected_of_eventuallyEq hu (connected_regular_ball hr A) hx'
    apply vector_eq_of_determines hx (hc _ hx') (hu _ hx')
    filter_upwards [ho.eventually_mem hx'] with y hy hys
    apply axisCauchy_eq hr ha' hi hy
    intro δ hδ
    filter_upwards [hys δ hδ,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)] with z hz hz' hzr
    obtain ⟨h1,h2⟩ := update_in_box hr (ball_subset_closedBall hy.1) hy.2 i (z := z) hz'
      (by simpa only [mem_closedBall,dist_zero_right] using hzr)
    obtain ⟨hm,he⟩ := (hb h1 h2).2
    simpa only [he,mul_one] using hz _ hm
  filter_upwards [hU] with y hy δ hδ
  have hcont : Continuous (fun z : ℂ ↦ Function.update y i z) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const
  have h0 := (analytic_axisCauchy hr ha' i hy (w := 0) (by simpa using hr)).continuousAt
  have ht : ContinuousAt (fun z : ℂ ↦ ‖z‖ * ‖axisCauchy i r f (Function.update y i z)‖) 0 :=
    continuousAt_id.norm.mul (h0.comp (x := 0) (f := fun z ↦ Function.update y i z)
      hcont.continuousAt).norm
  have he' : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ * ‖axisCauchy i r f (Function.update y i z)‖ < δ :=
    ht.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [mem_nhdsWithin_of_mem_nhds he',self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with z hz hn hz'
  have hzn : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz'
  have hm : Function.update y i z ∈ U := by
    refine ⟨?_,(update_in_box hr (ball_subset_closedBall hy.1) hy.2 i (z := z) hn hzn.le).2⟩
    rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro j
    by_cases hj : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact (norm_le_pi_norm y j).trans_lt (by simpa only [mem_ball,dist_zero_right] using hy.1)
  rw [← he hm]
  exact hz.le

/-- The samples need not be dense in any fixed punctured neighbourhood.
They can accumulate in disjoint patches for distinct coordinates. -/
theorem uniform_inverse_of_samples (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : SampledAxes A E L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ := by
  exact uniform_inverse_of_bounded_columns L hv hi (bounded_of_samples L hs)

/-- Controlling the inverse on determining families actually forces the
normal estimate on every sufficiently near regular slice. -/
theorem axisLittleO_of_samples (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : SampledAxes A E L) : AxisLittleO A E L := by
  obtain ⟨C,hC,hb⟩ := uniform_inverse_of_samples L hv hi hs
  obtain ⟨r,hr,hbox⟩ := nhds_basis_closedBall.eventually_iff.mp (eventually_nhdsWithin_iff.mp hb)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
    with y hy hball i _ δ hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds _ (lt_min hr (div_pos hδ hC)))] with z hz hz' v hv'
  rw [mem_closedBall,dist_zero_right,le_min_iff] at hz'
  obtain ⟨h1,h2⟩ := update_in_box hr hball hy i (z := z) hz hz'.1
  refine (mul_le_mul_of_nonneg_left (hbox h1 h2 v hv') (norm_nonneg z)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hz'.2) (norm_nonneg _)

/-- A common local Plücker pivot and analytic coordinates at the crossing
from determining samples, without specifying any boundary fibre of E. -/
theorem exists_sampled_plucker {m : ℕ} (b : Basis (Fin m) ℂ W) (L : W →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hi : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, L v = 0 → v = 0)
    (hs : SampledAxes A E L) :
    ∃ (u : Cn n → Fin d → W) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧ minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  exact exists_axis_plucker b L hv hi (axisLittleO_of_samples L hv hi hs)

section RadialControl

/-! ### Choosing the readout without prescribing an injective projection

Use the positive ray in each normal coordinate, keeping the tangential
parameters free. At each angular comparison the approximating vector can
be chosen afresh, without a linear transport between the two fibres. The
radial comparison is made with a punctured fibre, not a boundary value.
Neither comparison is asserted here for arbitrary corrected period maps. -/

variable {T : Type*} {l : Filter T} {U V : T → Submodule ℂ W}

omit [FiniteDimensional ℂ W] in
private theorem frequent_vector_of_gap {x : W} {r K : ℝ} (hr : 0 < r)
    (hk : ‖x‖ + r / 2 ≤ K)
    (hx : ∃ᶠ t in l, ∃ v ∈ ball x (r / 2), v ∈ U t)
    (hg : ∀ᶠ t in l, ∀ v ∈ U t, ∃ w ∈ V t, ‖w - v‖ ≤ (r / 2 / K) * ‖v‖) :
    ∃ᶠ t in l, ∃ w ∈ ball x r, w ∈ V t := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  apply (hx.and_eventually hg).mono
  rintro t ⟨⟨v,hv,hv'⟩,ht⟩
  obtain ⟨w,hw,hd⟩ := ht v hv'
  rw [mem_ball] at hv
  have hn : ‖v‖ ≤ K := calc
    ‖v‖ ≤ ‖x‖ + ‖v - x‖ := by simpa using norm_add_le x (v - x)
    _ ≤ K := (add_le_add_right (by rw [← dist_eq_norm]; exact hv.le : ‖v - x‖ ≤ r / 2) _).trans hk
  have hwv : dist w v ≤ r / 2 := by
    rw [dist_eq_norm]
    exact hd.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq
      (div_mul_cancel₀ _ hK.ne'))
  exact ⟨w,mem_ball.mpr ((dist_triangle w v x).trans_lt (by linarith)),hw⟩

omit [FiniteDimensional ℂ W] in
/-- Vanishing one-sided gap suffices to transfer every limiting direction. -/
theorem limitSpan_le_of_gap
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ v ∈ U t, ∃ w ∈ V t, ‖w - v‖ ≤ ε * ‖v‖) :
    limitSpan l U ≤ limitSpan l V := by
  apply Submodule.span_mono
  intro x hx S hS
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  have hf := frequent_vector_of_gap hr (le_refl (‖x‖ + r / 2))
    (hx _ (ball_mem_nhds x (half_pos hr))) (hg _ (by positivity))
  exact hf.mono fun _ ⟨w,hw,hw'⟩ ↦ ⟨w,hs hw,hw'⟩

/-- A rank bound on approximants suffices. For each tolerance a *different*
plane may be used. Simultaneously perturb an independent family of cluster
vectors into that plane, using openness of linear independence. -/
theorem finrank_limitSpan_le_of_approx
    (hg : ∀ ε : ℝ, 0 < ε → ∃ P : Submodule ℂ W, finrank ℂ P ≤ d ∧
      ∀ᶠ t in l, ∀ v ∈ U t, ∃ w ∈ P, ‖w - v‖ ≤ ε * ‖v‖) :
    finrank ℂ (limitSpan l U) ≤ d := by
  let S : Set W := {x | ∀ N ∈ 𝓝 x, ∃ᶠ t in l, ∃ v ∈ N, v ∈ U t}
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hi.eventually
  obtain ⟨P,hP,hg'⟩ := hg (r / 2 / (‖f‖ + r / 2)) (by positivity)
  have happ (i) : ∃ w : P, dist (w : W) (f i) < r := by
    have hf' := frequent_vector_of_gap (V := fun _ ↦ P) hr
      (add_le_add_left (norm_le_pi_norm f i) (r / 2)) (hf i _ (ball_mem_nhds _ (half_pos hr))) hg'
    obtain ⟨_,w,hw,hwp⟩ := hf'.exists
    exact ⟨⟨w,hwp⟩,hw⟩
  choose g hdist using happ
  have hi' : LinearIndependent ℂ g := .of_comp P.subtype
    (hball ((dist_pi_lt_iff hr).mpr hdist))
  have hle := hi'.fintype_card_le_finrank.trans hP
  rw [Fintype.card_fin] at hle
  exact hle

/-- Radialize only the deleted coordinates indicated by `S`. -/
def radialPart (S : Finset (Fin n)) (y : Cn n) : Cn n :=
  fun i ↦ if i ∈ S then (‖y i‖ : ℂ) else y i

private theorem radialPart_tendsto (S : Finset (Fin n)) :
    Tendsto (radialPart S) (𝓝[regularAxes A] (0 : Cn n)) (𝓝[regularAxes A] 0) := by
  have hc : Continuous (radialPart S) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S <;> simp only [radialPart,hi,ite_true,ite_false] <;> fun_prop
  have h0 : radialPart S 0 = 0 := by ext i; simp [radialPart]
  have ht := hc.tendsto 0
  rw [h0] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hn := Finset.prod_ne_zero_iff.mp hy i hi
  by_cases h : i ∈ S <;> simp [radialPart,h,hn]

/-- Compare each point of each normal circle to the point with positive real
coordinate. The other coordinates are fixed during a comparison. -/
def CircleOscillation (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W) : Prop :=
  ∀ i ∈ A, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n),
    ∀ v ∈ E y, ∃ w ∈ E (Function.update y i (‖y i‖ : ℂ)), ‖w - v‖ ≤ ε * ‖v‖

omit [FiniteDimensional ℂ W] in
private theorem limitSpan_le_radial {l : Filter (Cn n)} (ho : CircleOscillation A E)
    (hl : l ≤ 𝓝[regularAxes A] (0 : Cn n)) :
    limitSpan l E ≤ limitSpan l (E ∘ radialPart A) := by
  have h (S : Finset (Fin n)) (hs : S ⊆ A) : limitSpan l E ≤ limitSpan l (E ∘ radialPart S) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : E ∘ radialPart ∅ = E := by
        funext y
        apply congrArg E
        ext i; simp [radialPart]
      rw [he]
    | @insert i S hi ih =>
      apply (ih (fun _ hj ↦ hs (Finset.mem_insert_of_mem hj))).trans
      apply limitSpan_le_of_gap
      intro ε hε
      have he (y : Cn n) : radialPart (insert i S) y =
          Function.update (radialPart S y) i (‖radialPart S y i‖ : ℂ) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [radialPart,hi]
        · simp [radialPart,hj]
      filter_upwards [((radialPart_tendsto S).mono_left hl).eventually
        (ho i (hs (Finset.mem_insert_self _ _)) ε hε)] with y hy
      simpa only [Function.comp_apply,he] using hy
  exact h A (Finset.Subset.refl _)

omit [FiniteDimensional ℂ W] in
/-- Under the circle test no extra limiting directions appear off the
positive radial slice, even at a crossing. -/
theorem limitSpan_radial (ho : CircleOscillation A E) :
    limitSpan (𝓝[regularAxes A] (0 : Cn n)) E =
      limitSpan (𝓝[regularAxes A] (0 : Cn n)) (E ∘ radialPart A) := by
  refine le_antisymm (limitSpan_le_radial ho le_rfl) (Submodule.span_mono ?_)
  intro v hv N hN hn
  exact hv N hN ((radialPart_tendsto A).eventually hn)

/-- On the positive radial slice one comparison fibre per tolerance is
enough. The comparison fibre can be taken arbitrarily close to the origin. -/
def RadialCauchy (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[regularAxes A] (0 : Cn n),
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E (radialPart A y),
      ∃ w ∈ E (radialPart A t), ‖w - v‖ ≤ ε * ‖v‖

/-- The projection and a uniform bound are outputs. No marked lift,
limiting plane, common pivot, or injectivity off the divisor is an input. -/
theorem uniform_inverse_of_circles
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) (hc : RadialCauchy A E) :
    ∃ (L : W →ₗ[ℂ] (Fin d → ℂ)) (C : ℝ), 0 < C ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ := by
  have h : finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) ≤ d := by
    rw [limitSpan_radial ho]
    apply finrank_limitSpan_le_of_approx
    intro ε hε
    obtain ⟨t,ht,ht'⟩ := ((hc ε hε).and_eventually hd).exists
    exact ⟨E (radialPart A t),ht',ht⟩
  obtain ⟨a,ha⟩ := exists_readout _ h
  exact ⟨readout a d,uniform_inverse _ ha⟩

/-- Choose one pivot at the crossing from corrected punctured data alone.
Its normalized minors evaluate correctly on *any* independent frame of the
nearby fibres, without a preassigned identification of determinant lines. -/
theorem exists_circle_plucker {m : ℕ} (b : Basis (Fin m) ℂ W)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) (hc : RadialCauchy A E) :
    ∃ (u : Cn n → Fin d → W) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧ minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  obtain ⟨L,C,_,hb⟩ := uniform_inverse_of_circles hd ho hc
  obtain ⟨u,hu,hu0,_,he⟩ := germs_of_subpole L hv (ε := 0) (C := C) zero_lt_one (by
    simpa only [neg_zero,Real.rpow_zero,mul_one] using hb)
  obtain ⟨a,ha,hk,he'⟩ := exists_plucker_of_analytic_span b hu hu0 (he.mono fun _ h ↦ h.2.2)
  exact ⟨u,a,hu,ha,hk,he'⟩

end RadialControl

/-! ### Smallest normal coordinates

Restricting to these circles allows estimates in which each of the other
normal logarithms is bounded by the logarithm of the tested radius. When
several coordinates tie for the minimum, we can turn any subset of them
onto the real ray: the first rotation preserves every remaining modulus. -/

/-- One-sided comparison only on circles of minimum normal radius. -/
def MinimumOscillation (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W) : Prop :=
  ∀ i ∈ A, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n),
    (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
    ∀ v ∈ E y, ∃ w ∈ E (Function.update y i (‖y i‖ : ℂ)), ‖w - v‖ ≤ ε * ‖v‖

omit [FiniteDimensional ℂ W] in
theorem CircleOscillation.minimum (ho : CircleOscillation A E) : MinimumOscillation A E :=
  fun i hi ε hε ↦ (ho i hi ε hε).mono fun _ h _ ↦ h

omit [FiniteDimensional ℂ W] in
private theorem radial_min_gap (ho : MinimumOscillation A E) (S : Finset (Fin n))
    (hs : S ⊆ A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ i ∈ S, ∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
      ∀ v ∈ E y, ∃ w ∈ E (radialPart S y), ‖w - v‖ ≤ ε * ‖v‖ := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards with y _ v hv
    have he : radialPart ∅ y = y := by ext j; simp [radialPart]
    exact ⟨v,by rwa [he],by rw [sub_self,norm_zero]; positivity⟩
  | @insert i S hi ih =>
    let δ := min 1 (ε / 3)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hiA := hs (Finset.mem_insert_self _ _)
    filter_upwards [ih (fun _ hj ↦ hs (Finset.mem_insert_of_mem hj)) δ hδ,
      (radialPart_tendsto (A := A) S).eventually (ho i hiA δ hδ)] with y hy ht hmin v hv
    obtain ⟨w,hw,hvw⟩ := hy (fun j hj ↦ hmin j (Finset.mem_insert_of_mem hj)) v hv
    have he (j) : ‖radialPart S y j‖ = ‖y j‖ := by
      by_cases hj : j ∈ S <;> simp [radialPart,hj]
    have hm (j) (hj : j ∈ A) : ‖radialPart S y i‖ ≤ ‖radialPart S y j‖ := by
      rw [he,he]; exact hmin i (Finset.mem_insert_self _ _) j hj
    obtain ⟨u,hu,hwu⟩ := ht hm w hw
    have hu' : radialPart (insert i S) y =
        Function.update (radialPart S y) i (‖radialPart S y i‖ : ℂ) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [radialPart,hi]
      · simp [radialPart,hj]
    refine ⟨u,by rwa [hu'],?_⟩
    have hw' : ‖w‖ ≤ 2 * ‖v‖ := by
      have hwv : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by simpa using norm_add_le v (w - v)
      linarith only [hwv,hvw,
        mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_left _ _) (norm_nonneg v)]
    linarith only [norm_sub_le_norm_sub_add_norm_sub u w v,hvw,hwu,
      mul_le_mul_of_nonneg_left hw' hδ.le,
      mul_le_mul_of_nonneg_right (show δ ≤ ε / 3 from min_le_right _ _) (norm_nonneg v)]

/-! ### A circle criterion without a radial limit hypothesis

Starting with a readout at just one radius, compare its normalized columns
on two concentric circles by the constant Laurent coefficient. Continuous
induction in the inner radius prevents loss of the pivot. No frame or rank
is specified at the centre, and the argument does not estimate derivatives
in radial directions. -/

namespace Angular
open Metric

variable {L : W →ₗ[ℂ] (Fin d → ℂ)} {C B : ℝ} {P Q : Submodule ℂ W}

private def Reads (L : W →ₗ[ℂ] (Fin d → ℂ)) (C : ℝ) (P : Submodule ℂ W) : Prop :=
  ∀ v ∈ P, ‖v‖ ≤ C * ‖L v‖

omit [FiniteDimensional ℂ W] in
private theorem Reads.injective (h : Reads L C P) : ∀ v ∈ P, L v = 0 → v = 0 := by
  intro v hv he
  have hi := h v hv
  rw [he,norm_zero,mul_zero] at hi
  exact norm_le_zero_iff.mp hi

omit [FiniteDimensional ℂ W] in
private theorem Reads.mono (h : Reads L C P) (hc : C ≤ B) : Reads L B P :=
  fun v hv ↦ (h v hv).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- Closedness at a full-rank point. We only need a frequent estimate in the
source filter, which may approach along a real segment in a complex chart. -/
private theorem reads_limit {T : Type*} {l : Filter T} {φ : T → Cn n}
    (ht : Tendsto φ l (𝓝 x)) (hv : HasColumns E d x) (hd : finrank ℂ (E x) ≤ d)
    (hf : ∃ᶠ t in l, Reads L C (E (φ t))) : Reads L C (E x) := by
  obtain ⟨a,ha,hh⟩ := hv
  have hs : Submodule.span ℂ (Set.range (fun i ↦ a i x)) = E x := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (hh i).2.self_of_nhds)
    · rwa [finrank_span_eq_card ha,Fintype.card_fin]
  intro v h
  rw [← hs] at h
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have hu := tendsto_finsetSum (s := Finset.univ) fun i _ ↦
    (((hh i).1.continuousAt.tendsto).comp ht).const_smul (c i)
  apply le_of_tendsto_of_tendsto_of_frequently hu.norm
    (((L.continuous_of_finiteDimensional.tendsto _).comp hu).norm.const_mul C)
  exact (hf.and_eventually (ht.eventually (eventually_all.mpr fun i ↦ (hh i).2))).mono fun t h ↦
    h.1 _ ((E (φ t)).sum_mem fun i _ ↦ (E (φ t)).smul_mem _ (h.2 i))

/-- Strict slack in a norm bound persists. Use the local right inverse on
standard vectors, then sum the errors in these finitely many columns. -/
private theorem reads_near (h : Reads L C (E x)) (hv : HasColumns E d x) (hc : C < B) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (E y) ≤ d → Reads L B (E y) := by
  let e := Pi.basisFun ℂ (Fin d)
  choose u hu he using fun i ↦ hv.interpolate L h.injective (e i)
  let f (y : Cn n) (c : Fin d → ℂ) := ∑ i, c i • u i y
  have hl (y) (hy : ∀ i, u i y ∈ E y ∧ L (u i y) = e i) (c) :
      f y c ∈ E y ∧ L (f y c) = c := by
    refine ⟨(E y).sum_mem fun i _ ↦ (E y).smul_mem _ (hy i).1,?_⟩
    simp only [f,map_sum,map_smul,fun i ↦ (hy i).2]
    simpa only [e,Pi.basisFun_repr] using e.sum_repr c
  have hx := hl x (fun i ↦ (he i).self_of_nhds)
  have ht : Tendsto (fun y ↦ ∑ i, ‖u i x - u i y‖) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_finsetSum (s := Finset.univ) fun i _ ↦
      ((tendsto_const_nhds (x := u i x)).sub (hu i).continuousAt.tendsto).norm)
  filter_upwards [eventually_all.mpr he,ht.eventually_lt_const (sub_pos.mpr hc)] with y hy he' hd
  have hi : LinearIndependent ℂ (fun i ↦ u i y) := by
    apply LinearIndependent.of_comp L
    rw [show L ∘ (fun i ↦ u i y) = ⇑e from funext fun i ↦ (hy i).2]
    exact e.linearIndependent
  have hs : Submodule.span ℂ (Set.range (fun i ↦ u i y)) = E y := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (hy i).1)
    · rwa [finrank_span_eq_card hi,Fintype.card_fin]
  intro v hmem
  rw [← hs] at hmem
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  change ‖f y c‖ ≤ B * ‖L (f y c)‖
  rw [(hl y hy c).2]
  have hf := h _ (hx c).1
  rw [(hx c).2] at hf
  have hb : ‖f x c - f y c‖ ≤ ‖c‖ * ∑ i, ‖u i x - u i y‖ := by
    simp only [f,← Finset.sum_sub_distrib,← smul_sub,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
  have hle := mul_le_mul_of_nonneg_left he'.le (norm_nonneg c)
  linarith only [hf,hb,hle,norm_le_norm_add_norm_sub (f x c) (f y c)]

/-- Quantitative one-sided comparison. The same tolerance works for every
subspace read by `L` with constant `B`, including a zero-dimensional step. -/
private theorem choose_gap (L : W →ₗ[ℂ] (Fin d → ℂ)) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P Q : Submodule ℂ W, Reads L B Q →
      (∀ v ∈ P, ∃ w ∈ Q, ‖w - v‖ ≤ ε * ‖v‖) →
      Reads L (B+1) P ∧ ∀ v ∈ P, ∀ u ∈ Q, L u = L v → ‖v - u‖ ≤ ‖L v‖ / 4 := by
  let K := ‖L.toContinuousLinearMap‖
  have hK : 0 ≤ K := norm_nonneg _
  have hpos : 0 < 4 * (B+1) * (1+B*K) := by positivity
  refine ⟨_,inv_pos.mpr hpos,fun U V hv hg ↦ ?_⟩
  have aux (v : W) (h : v ∈ U) : ∃ w ∈ V,
      ‖L (w-v)‖ ≤ K * ‖w-v‖ ∧ 4 * (B+1) * ((1+B*K) * ‖w-v‖) ≤ ‖v‖ := by
    obtain ⟨w,hw,he⟩ := hg v h
    exact ⟨w,hw,L.toContinuousLinearMap.le_opNorm _,by
      rw [← mul_assoc]; exact (le_inv_mul_iff₀ hpos).mp he⟩
  have hb : Reads L (B+1) U := by
    intro v h
    obtain ⟨w,hw,hl,he⟩ := aux v h
    have hle := norm_le_norm_add_norm_sub (L v) (L w)
    rw [map_sub,norm_sub_rev (L w) (L v)] at hl
    have hh : ‖v‖ ≤ B * ‖L v‖ + (1+B*K) * ‖w-v‖ := by
      linarith only [norm_le_norm_add_norm_sub w v,hv w hw,
        mul_le_mul_of_nonneg_left (hle.trans (add_le_add_right hl _)) hB.le]
    have hn : 0 ≤ (1+B*K) * ‖w-v‖ := by positivity
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ B+1 by positivity)
    apply le_of_mul_le_mul_left _ hB
    linarith only [hm,he,mul_nonneg (show 0 ≤ B+1 by positivity) hn]
  refine ⟨hb,?_⟩
  intro v h u hu heq
  obtain ⟨w,hw,hl,he⟩ := aux v h
  have hw' := hv _ (V.sub_mem hw hu)
  rw [map_sub,heq,← map_sub] at hw'
  have hle : ‖v-u‖ ≤ (1+B*K) * ‖w-v‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub v w u
    rw [norm_sub_rev v w] at hh
    linarith only [hh,hw',mul_le_mul_of_nonneg_left hl hB.le]
  apply le_of_mul_le_mul_left _ (show 0 < B+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ B+1 by positivity),he,hb v h]

private theorem reads_normalized (h : Reads L C (E x)) (hv : HasColumns E d x)
    (hd : ∀ᶠ y in 𝓝 x, finrank ℂ (E y) ≤ d) (b : Fin d → ℂ) :
    let f := fun y ↦ Classical.epsilon fun v ↦ v ∈ E y ∧ L v = b
    AnalyticAt ℂ f x ∧ f x ∈ E x ∧ L (f x) = b := by
  obtain ⟨u,hu,he⟩ := hv.interpolate L h.injective b
  refine ⟨hu.congr ?_,Classical.epsilon_spec (p := fun v ↦ v ∈ E x ∧ L v = b)
    ⟨u x,he.self_of_nhds⟩⟩
  filter_upwards [he,hd,reads_near h hv (lt_add_one C)] with y hy hd' hr
  have hf := Classical.epsilon_spec (p := fun v ↦ v ∈ E y ∧ L v = b) ⟨u y,hy⟩
  exact sub_eq_zero.mp ((hr hd').injective _ ((E y).sub_mem hy.1 hf.1)
    (by rw [map_sub,hy.2,hf.2,sub_self]))

omit [FiniteDimensional ℂ W] in
private theorem mean_bound {f : ℂ → W} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) : ‖Real.circleAverage f 0 r‖ ≤ C := by
  have hp := Real.two_pi_pos
  rw [Real.circleAverage,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi) (f := fun θ ↦ f (circleMap 0 r θ)) (C := C) (fun θ _ ↦
      hf _ (by simpa only [mem_sphere,dist_zero_right] using circleMap_mem_sphere 0 hr.le θ))
  rwa [sub_zero,abs_of_pos hp,mul_comm C] at h

private theorem mean_eq {f : ℂ → W} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ha : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → AnalyticAt ℂ f z) :
    Real.circleAverage f 0 R = Real.circleAverage f 0 r := by
  let := FiniteDimensional.complete ℂ W
  have hR := hr.trans_le hrR
  rw [Real.circleAverage_eq_circleIntegral hR.ne',Real.circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR Set.countable_empty
  · intro z hz
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hz
    exact (ha z ⟨hz.2,hz.1⟩).continuousAt.continuousWithinAt
  · intro z hz
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_le] at hz
    exact (ha z ⟨hz.1.2.le,hz.1.1.le⟩).differentiableAt

/-- The constant Laurent coefficient compares two circles. No holomorphic
extension across the hole is required or used in this estimate. -/
private theorem mean_transfer {f : ℂ → W} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (ha : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → AnalyticAt ℂ f z)
    (ho : ∀ t ∈ Set.Icc r R, ∀ z : ℂ, ‖z‖ = t → ‖f z - f t‖ ≤ B) :
    ‖f r‖ ≤ ‖f R‖ + 2 * B := by
  let := FiniteDimensional.complete ℂ W
  have hR := hr.trans_le hrR
  have he := mean_eq hr hrR ha
  have hm (t : ℝ) (ht : t ∈ Set.Icc r R) : ‖Real.circleAverage f 0 t - f t‖ ≤ B := by
    have ht' := hr.trans_le ht.1
    have hc : ContinuousOn f (sphere 0 t) := by
      intro z hz
      rw [mem_sphere,dist_zero_right] at hz
      exact (ha z (hz.symm ▸ ht)).continuousAt.continuousWithinAt
    have hh := mean_bound (f := fun z ↦ f z - f t) ht' (ho t ht)
    rwa [Real.circleAverage_fun_sub (hc.circleIntegrable ht'.le) (circleIntegrable_const _ _ _),
      Real.circleAverage_const] at hh
  have hl := hm R ⟨hrR,le_rfl⟩
  rw [he,norm_sub_rev] at hl
  linarith only [hl,hm r ⟨le_rfl,hrR⟩,norm_le_norm_add_norm_sub (f R) (Real.circleAverage f 0 r),
    norm_le_norm_add_norm_sub (Real.circleAverage f 0 r) (f r)]

/-- The wide-annulus estimate. There is *no* bound on the middle circle in
its hypotheses. Apply conservation of the constant Laurent coefficient to
`w • dslope f a w`, small on the inner circle and close to `f w - f a` on
the outer one. Absorb the term in `‖f a‖` using the width of the annulus. -/
private theorem midcircle_deviation {f : ℂ → W} {ρ q : ℝ} (hρ : 0 < ρ) (hq : 8 ≤ q)
    (ha : ∀ z : ℂ, ‖z‖ ∈ Set.Icc (ρ/q) (q*ρ) → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ = ρ/q ∨ ‖z‖ = q*ρ → ‖f z‖ ≤ B)
    (a : ℂ) (h : ‖a‖ = ρ) :
    q * ‖Real.circleAverage f 0 (q*ρ) - f a‖ ≤ 16 * B := by
  let := FiniteDimensional.complete ℂ W
  have hq0 : 0 < q := by linarith
  have hr : 0 < ρ/q := by positivity
  have hR : 0 < q*ρ := by positivity
  have hmid : ρ ∈ Set.Icc (ρ/q) (q*ρ) := by
    refine ⟨(div_le_iff₀ hq0).mpr ?_,?_⟩ <;>
      linarith only [hρ,mul_le_mul_of_nonneg_right hq hρ.le]
  let g (w : ℂ) := w • dslope f a w
  have hg (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (ρ/q) (q*ρ)) : AnalyticAt ℂ g z := by
    let U : Set ℂ := {w | AnalyticAt ℂ f w}
    have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hw ↦
      AnalyticAt.eventually_analyticAt hw
    have hu : U ∈ 𝓝 a := hopen.mem_nhds (ha a (h.symm ▸ hmid))
    have hd : DifferentiableOn ℂ (dslope f a) U := (Complex.differentiableOn_dslope hu).mpr
      fun w hw ↦ (show AnalyticAt ℂ f w from hw).differentiableAt.differentiableWithinAt
    exact analyticAt_id.smul (hd.analyticOnNhd hopen z (ha z hz))
  have hs (w : ℂ) (hw : ‖w‖ = ρ/q ∨ ‖w‖ = q*ρ) (t : ℂ)
      (ht : q * ‖t‖ ≤ 2 * ‖w - a‖) : ‖t • dslope f a w‖ ≤ 2 * (B + ‖f a‖) / q := by
    rw [le_div_iff₀' hq0,norm_smul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
    rw [mul_assoc,← norm_smul,sub_smul_dslope]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_left (hb w hw) _)) (by norm_num)
  have hi : ‖Real.circleAverage g 0 (ρ/q)‖ ≤ 2 * (B + ‖f a‖) / q := by
    apply mean_bound hr
    intro w hw
    apply hs w (Or.inl hw) w
    have hw' : q * ‖w‖ = ρ := (mul_comm _ _).trans ((eq_div_iff hq0.ne').mp hw)
    have hle := norm_sub_norm_le a w
    rw [norm_sub_rev a w,h] at hle
    linarith only [hle,hw',mul_le_mul_of_nonneg_right hq (norm_nonneg w),norm_nonneg w]
  have ho : ‖Real.circleAverage (fun w ↦ g w - (f w - f a)) 0 (q*ρ)‖ ≤ 2 * (B + ‖f a‖) / q := by
    apply mean_bound hR
    intro w hw
    have he : g w - (f w - f a) = a • dslope f a w := by
      rw [← sub_smul_dslope f a w,sub_smul]; exact sub_sub_cancel _ _
    rw [he]
    apply hs w (Or.inr hw) a
    rw [h]
    linarith only [norm_sub_norm_le w a,hw,h,hρ,mul_le_mul_of_nonneg_right hq hρ.le]
  have htop (z : ℂ) (hz : z ∈ sphere 0 (q*ρ)) : ‖z‖ ∈ Set.Icc (ρ/q) (q*ρ) := by
    rw [mem_sphere,dist_zero_right] at hz
    rw [hz]; exact ⟨hmid.1.trans hmid.2,le_rfl⟩
  have hc : ContinuousOn f (sphere 0 (q*ρ)) := fun z hz ↦
    (ha z (htop z hz)).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (sphere 0 (q*ρ)) := fun z hz ↦
    (hg z (htop z hz)).continuousAt.continuousWithinAt
  have hcf : ContinuousOn (fun w ↦ f w - f a) (sphere 0 (q*ρ)) := fun z hz ↦
    (hc z hz).sub continuousWithinAt_const
  rw [Real.circleAverage_fun_sub (hcg.circleIntegrable hR.le) (hcf.circleIntegrable hR.le),
    Real.circleAverage_fun_sub (hc.circleIntegrable hR.le) (circleIntegrable_const _ _ _),
    Real.circleAverage_const,mean_eq hr (hmid.1.trans hmid.2) hg] at ho
  let μ := Real.circleAverage f 0 (q*ρ)
  have hμ : ‖μ‖ ≤ B := mean_bound hR (fun z hz ↦ hb z (Or.inr hz))
  have ht := norm_le_norm_add_norm_sub (Real.circleAverage g 0 (ρ/q)) (μ - f a)
  have hd : q * ‖μ - f a‖ ≤ 4 * (B + ‖f a‖) := by
    rw [le_div_iff₀' hq0] at hi ho
    linarith only [mul_le_mul_of_nonneg_left ht hq0.le,hi,ho]
  change q * ‖μ - f a‖ ≤ 16 * B
  linarith only [hμ,hd,norm_le_norm_add_norm_sub μ (f a),
    mul_le_mul_of_nonneg_right hq (norm_nonneg (μ - f a))]

/-- On the middle circle, two values differ by at most `32 / q` times a
bound on the two edge circles of a multiplicatively symmetric annulus. -/
theorem midcircle_bound {f : ℂ → W} {ρ q : ℝ} (hρ : 0 < ρ) (hq : 8 ≤ q)
    (ha : ∀ z : ℂ, ‖z‖ ∈ Set.Icc (ρ/q) (q*ρ) → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ = ρ/q ∨ ‖z‖ = q*ρ → ‖f z‖ ≤ B)
    {a b : ℂ} (h : ‖a‖ = ρ) (h' : ‖b‖ = ρ) : q * ‖f a - f b‖ ≤ 32 * B := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (f a) (Real.circleAverage f 0 (q*ρ)) (f b)
  rw [norm_sub_rev (f a) (Real.circleAverage f 0 (q*ρ))] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ q by linarith),
    midcircle_deviation hρ hq ha hb a h,midcircle_deviation hρ hq ha hb b h']

variable {φ : ℂ → Cn n} {R : ℝ}

private def Slice (E : Cn n → Submodule ℂ W) (d : ℕ) (φ : ℂ → Cn n) (R : ℝ) : Prop :=
  ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → AnalyticAt ℂ φ z ∧ HasColumns E d (φ z) ∧
    ∀ᶠ y in 𝓝 (φ z), finrank ℂ (E y) ≤ d

private def AngularBound (E : Cn n → Submodule ℂ W) (φ : ℂ → Cn n) (R : ℝ)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) (B : ℝ) : Prop :=
  ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → Reads L B (E (φ (‖z‖ : ℂ))) →
    Reads L (B+1) (E (φ z)) ∧ ∀ v ∈ E (φ z), ∀ u ∈ E (φ (‖z‖ : ℂ)),
      L u = L v → ‖v - u‖ ≤ ‖L v‖ / 4

private theorem reads_annulus (hs : Slice E d φ R) (ho : AngularBound E φ R L (C+2))
    (hR : Reads L C (E (φ R))) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ t ∈ Set.Icc r R, Reads L (C+2) (E (φ t))) : Reads L (C+1) (E (φ r)) := by
  intro v hv
  let u := fun y ↦ Classical.epsilon fun w ↦ w ∈ E y ∧ L w = L v
  let f := u ∘ φ
  have hh (z : ℂ) (hz : ‖z‖ ∈ Set.Icc r R) :
      AnalyticAt ℂ f z ∧ f z ∈ E (φ z) ∧ L (f z) = L v := by
    obtain ⟨ha,hc,hd⟩ := hs z (hr.trans_le hz.1) hz.2
    have h := (ho z (hr.trans_le hz.1) hz.2 (hb _ hz)).1
    have ht := reads_normalized h hc hd (L v)
    exact ⟨ht.1.comp ha,ht.2⟩
  have hf (t : ℝ) (ht : t ∈ Set.Icc r R) := (hh t (by
    rw [Complex.norm_real,Real.norm_of_nonneg (hr.trans_le ht.1).le]; exact ht)).2
  have hg (t : ℝ) (ht : t ∈ Set.Icc r R) (z : ℂ) (hz : ‖z‖ = t) : ‖f z - f t‖ ≤ ‖L v‖ / 4 := by
    subst t
    have hz' := (hh z ht).2
    have hh' := hf _ ht
    have h := (ho z (hr.trans_le ht.1) ht.2 (hb _ ht)).2 _ hz'.1 _ hh'.1 (hh'.2.trans hz'.2.symm)
    rwa [hz'.2] at h
  have hfr := hf r ⟨le_rfl,hrR⟩
  have hfr' : f r = v := sub_eq_zero.mp ((hb r ⟨le_rfl,hrR⟩).injective _
    ((E (φ r)).sub_mem hfr.1 hv) (by rw [map_sub,hfr.2,sub_self]))
  have h := mean_transfer hr hrR (fun z hz ↦ (hh z hz).1) hg
  rw [hfr'] at h
  have hft := hf R ⟨hrR,le_rfl⟩
  have hle := hR _ hft.1
  rw [hft.2] at hle
  linarith only [hle,h,norm_nonneg (L v)]

/-- Continue towards the puncture. For the reversed radius `-t`, the set
with bound `C+2` is closed, and the annulus estimate improves the bound at
its leading edge to `C+1`. Thus there is no first loss of transversality. -/
private theorem reads_radius (hs : Slice E d φ R) (ho : AngularBound E φ R L (C+2))
    (hR : Reads L C (E (φ R))) {r : ℝ} (hz : 0 < r) (hzR : r ≤ R) :
    Reads L (C+2) (E (φ r)) := by
  let g : ℝ → Cn n := fun t ↦ φ ((-t : ℝ) : ℂ)
  let s : Set ℝ := {t | Reads L (C+2) (E (g t))}
  have hh (t : ℝ) (ht : t ∈ Set.Icc (-R) (-r)) :
      ContinuousAt g t ∧ HasColumns E d (g t) ∧ ∀ᶠ y in 𝓝 (g t), finrank ℂ (E y) ≤ d := by
    have h1 : 0 < -t := by linarith [ht.2]
    have h2 : ‖((-t : ℝ) : ℂ)‖ = -t := by rw [Complex.norm_real,Real.norm_of_nonneg h1.le]
    have h := hs ((-t : ℝ) : ℂ) (by rw [h2]; exact h1) (by rw [h2]; linarith [ht.1])
    exact ⟨h.1.continuousAt.comp (f := fun u : ℝ ↦ ((-u : ℝ) : ℂ)) (by fun_prop),h.2⟩
  have hc : IsClosed (s ∩ Set.Icc (-R) (-r)) := by
    apply isClosed_iff_frequently.mpr
    intro t ht
    have ht' := isClosed_iff_frequently.mp isClosed_Icc t (ht.mono fun _ h ↦ h.2)
    obtain ⟨ha,hv,hd⟩ := hh t ht'
    exact ⟨reads_limit ha.tendsto hv hd.self_of_nhds (ht.mono fun _ h ↦ h.1),ht'⟩
  have ha : -R ∈ s := by
    change Reads L (C+2) (E (φ ((- -R : ℝ) : ℂ)))
    rw [neg_neg]
    exact hR.mono (by linarith)
  have hsub : Set.Icc (-R) (-r) ⊆ s := by
    apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha
    intro t ht ht'
    obtain ⟨ha',hv,hd⟩ := hh t ⟨ht.1,ht.2.le⟩
    have hb : Reads L (C+1) (E (g t)) := by
      apply reads_annulus (r := -t) hs ho hR (by linarith [ht.2]) (by linarith [ht.1])
      intro u hu
      have h : -u ∈ s := ht' ⟨by linarith [hu.2],by linarith [hu.1]⟩
      change Reads L (C+2) (E (φ ((- -u : ℝ) : ℂ))) at h
      rwa [neg_neg] at h
    apply mem_nhdsWithin_of_mem_nhds
    exact ha'.tendsto.eventually ((reads_near hb hv (B := C+2) (by linarith)).mp
      (hd.mono fun _ h hl ↦ hl h))
  have h : -r ∈ s := hsub ⟨neg_le_neg hzR,le_rfl⟩
  change Reads L (C+2) (E (φ ((- -r : ℝ) : ℂ))) at h
  rwa [neg_neg] at h

/-- Along one ultrafilter, independently chosen cluster vectors can be
approximated simultaneously in the *same* fibre. -/
private theorem rank_ultra {T : Type*} {l : Ultrafilter T} {U : T → Submodule ℂ W}
    (hd : ∀ᶠ t in (l : Filter T), finrank ℂ (U t) ≤ d) :
    finrank ℂ (limitSpan l U) ≤ d := by
  let S : Set W := {x | ∀ N ∈ 𝓝 x, ∃ᶠ t in (l : Filter T), ∃ v ∈ N, v ∈ U t}
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hi.eventually
  obtain ⟨t,ht,ha⟩ := (hd.and (eventually_all.mpr fun i ↦
    Ultrafilter.frequently_iff_eventually.mp (hf i _ (ball_mem_nhds _ hr)))).exists
  have h (i) : ∃ w : U t, dist (w : W) (f i) < r := by
    obtain ⟨w,hw,he⟩ := ha i
    exact ⟨⟨w,he⟩,hw⟩
  choose g hg using h
  have hi' : LinearIndependent ℂ g := .of_comp (U t).subtype
    (hball ((dist_pi_lt_iff hr).mpr hg))
  have hle := hi'.fintype_card_le_finrank.trans ht
  rw [Fintype.card_fin] at hle
  exact hle

/-- The rank cap only has to be checked on the positive radial slice. -/
theorem rank_of_oscillation (ho : CircleOscillation A E)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d) :
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d := by
  let l := 𝓝[regularAxes A] (0 : Cn n)
  by_contra hn
  let s := {y | ¬ finrank ℂ (E y) ≤ d}
  have hf : ∃ᶠ y in l, y ∈ s := fun h ↦ hn (h.mono fun _ hx ↦ not_not.mp hx)
  have : (l ⊓ 𝓟 s).NeBot := frequently_iff_neBot.mp hf
  let u := Ultrafilter.of (l ⊓ 𝓟 s)
  have hu : (u : Filter (Cn n)) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hV := rank_ultra (l := u) (U := E ∘ radialPart A) (hd.filter_mono hu)
  have hle := limitSpan_le_radial ho hu
  have hr := (Submodule.finrank_mono hle).trans hV
  obtain ⟨a,ha⟩ := exists_readout _ hr
  obtain ⟨c,_,hc⟩ := uniform_inverse (readout a d) ha
  have hs : ∀ᶠ y in (u : Filter (Cn n)), y ∈ s :=
    le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  obtain ⟨y,hy,h⟩ := (hs.and hc).exists
  have hi : Function.Injective ((readout a d).comp (E y).subtype) := by
    intro v w he
    apply Subtype.ext
    exact sub_eq_zero.mp ((show Reads (readout a d) c (E y) from h).injective _
      ((E y).sub_mem v.property w.property) (by rw [map_sub]; exact sub_eq_zero.mpr he))
  exact hy (by simpa using LinearMap.finrank_le_finrank_of_injective hi)

/-- All coordinates in `S` are temporarily frozen at one positive radius.
Other normal coordinates and all tangential parameters are free. -/
private def freeze (S : Finset (Fin n)) (t : ℝ) (y : Cn n) : Cn n :=
  fun i ↦ if i ∈ S then (t : ℂ) else y i

private theorem anchor_tendsto (A : Finset (Fin n)) :
    Tendsto (fun t ↦ freeze A t 0) (𝓝[>] (0 : ℝ)) (𝓝[regularAxes A] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t ↦ freeze A t 0) := by
      apply continuous_pi
      intro i
      by_cases hi : i ∈ A <;> simp only [freeze,hi,ite_true,ite_false] <;> fun_prop
    have h := hc.tendsto 0
    have he : freeze A 0 0 = 0 := by ext i; simp [freeze]
    rw [he] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by simp [freeze,hi,ht'.ne']

/-- Move a block of tied, currently smallest coordinates on its diagonal disc.
At the target radius turn just one coordinate to its prescribed angle. The
same radius bound works for all choices of the block and that coordinate. -/
private theorem release_one (ho : MinimumOscillation A E)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y ∧
      ∀ᶠ z in 𝓝 y, finrank ℂ (E z) ≤ d)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ S : Finset (Fin n), S ⊆ A → ∀ t : ℝ, t < R →
      ∀ y ∈ ball (0 : Cn n) R ∩ regularAxes A, (∀ j ∈ A, j ∉ S → t ≤ ‖y j‖) →
      Reads L C (E (freeze S t y)) → ∀ i ∈ S, ‖y i‖ ≤ t →
        Reads L (C+2+1) (E (freeze (S.erase i) ‖y i‖ y)) := by
  obtain ⟨ε,hε,hgap⟩ := choose_gap L (show 0 < C+2 by positivity)
  have hall : ∀ᶠ x in 𝓝[regularAxes A] (0 : Cn n), ∀ S : Finset (Fin n), S ⊆ A →
      (∀ i ∈ S, ∀ j ∈ A, ‖x i‖ ≤ ‖x j‖) →
      ∀ v ∈ E x, ∃ w ∈ E (radialPart S x), ‖w - v‖ ≤ ε * ‖v‖ := by
    apply eventually_all.mpr
    intro S
    by_cases h : S ⊆ A
    · exact (radial_min_gap ho S h ε hε).mono fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ hs ↦ (h hs).elim
  obtain ⟨R,hR,hn⟩ := Metric.mem_nhdsWithin_iff.mp (hv.and hall)
  refine ⟨R,hR,?_⟩
  intro S hS t ht y hy hout hstart i hi hit
  have hr := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hy.2 i (hS hi))
  have hm (T : Finset (Fin n)) (z : ℂ) (hz : 0 < ‖z‖) (hzt : ‖z‖ ≤ t) :
      (fun j ↦ if j ∈ T then z else y j) ∈ ball (0 : Cn n) R ∩ regularAxes A := by
    constructor
    · rw [mem_ball,dist_zero_right,pi_norm_lt_iff hR]
      intro j
      split
      · exact hzt.trans_lt ht
      exact (norm_le_pi_norm y j).trans_lt (by simpa [mem_ball] using hy.1)
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      split
      · exact norm_pos_iff.mp hz
      exact Finset.prod_ne_zero_iff.mp hy.2 j hj
  let ψ : ℂ → Cn n := fun z j ↦ if j ∈ S then z else y j
  have hs : Slice E d ψ t := by
    intro z hz hzt
    refine ⟨?_,(hn (hm S z hz hzt)).1⟩
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases hj : j ∈ S
    · simp only [hj,ite_true]; exact analyticAt_id
    · simp only [hj,ite_false]; exact analyticAt_const
  have ha : AngularBound E ψ t L (C+2) := by
    intro z hz hzt hq
    apply hgap _ _ hq
    have he : ψ (‖z‖ : ℂ) = radialPart S (ψ z) := by
      ext j; by_cases hj : j ∈ S <;> simp [ψ,radialPart,hj]
    rw [he]
    apply (hn (hm S z hz hzt)).2 S hS
    intro k hk j hj
    by_cases hj' : j ∈ S
    · simp [hk,hj']
    · simpa only [hk,hj',ite_true,ite_false] using hzt.trans (hout j hj hj')
  have hb : Reads L (C+2) (E (freeze S ‖y i‖ y)) := reads_radius hs ha hstart hr hit
  let x := freeze (S.erase i) ‖y i‖ y
  have hx : x ∈ ball (0 : Cn n) R ∩ regularAxes A :=
    hm _ (‖y i‖ : ℂ) (by simpa using hr) (by simpa using hit)
  have he : freeze S ‖y i‖ y = radialPart {i} x := by
    ext j
    by_cases hj : j = i
    · subst j; simp [x,freeze,radialPart,hi]
    · simp [x,freeze,radialPart,hj]
  refine (hgap _ _ hb ?_).1
  rw [he]
  apply (hn hx).2 {i} (Finset.singleton_subset_iff.mpr (hS hi))
  intro k hk j hj
  obtain rfl := Finset.mem_singleton.mp hk
  by_cases hji : j = k
  · subst j; exact le_rfl
  by_cases hj' : j ∈ S
  · simp [x,freeze,hji,hj']
  · simpa [x,freeze,hj'] using hit.trans (hout j hj hj')

/-- Successively release a coordinate of largest *target* modulus. The
unassigned coordinates stay tied at the smallest current radius; ties in
those target moduli require neither a perturbation nor a strict ordering. -/
private theorem release (ho : MinimumOscillation A E)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y ∧
      ∀ᶠ z in 𝓝 y, finrank ℂ (E z) ≤ d)
    (L : W →ₗ[ℂ] (Fin d → ℂ)) (k : ℕ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∃ R : ℝ, 0 < R ∧ ∀ S : Finset (Fin n), S ⊆ A → S.card ≤ k →
      ∀ t : ℝ, t < R → ∀ y ∈ ball (0 : Cn n) R ∩ regularAxes A,
      (∀ j ∈ S, ‖y j‖ ≤ t) → (∀ j ∈ A, j ∉ S → t ≤ ‖y j‖) →
      Reads L C (E (freeze S t y)) → Reads L B (E y) := by
  induction k generalizing C with
  | zero =>
    refine ⟨C,hC,1,zero_lt_one,?_⟩
    intro S _ hcard t _ y _ _ _ hstart
    have hS := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have he : freeze S t y = y := by ext j; simp [freeze,hS]
    rwa [he] at hstart
  | succ k ih =>
    obtain ⟨R,hR,hstep⟩ := release_one ho hv L hC
    obtain ⟨B,hB,R',hR',hrec⟩ := ih (C := C+2+1) (by positivity)
    refine ⟨B,hB,min R R',lt_min hR hR',?_⟩
    intro S hS hcard t ht y hy hin hout hstart
    have hy' : y ∈ ball (0 : Cn n) R' ∩ regularAxes A :=
      ⟨ball_subset_ball (min_le_right _ _) hy.1,hy.2⟩
    rcases S.eq_empty_or_nonempty with h | h
    · exact hrec S hS (by simp [h]) t (lt_min_iff.mp ht).2 y hy' hin hout
        (hstart.mono (by linarith))
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (fun j ↦ ‖y j‖) h
    have hnext := hstep S hS t (lt_min_iff.mp ht).1 y
      ⟨ball_subset_ball (min_le_left _ _) hy.1,hy.2⟩ hout hstart i hi (hin i hi)
    refine hrec (S.erase i) ((Finset.erase_subset _ _).trans hS) ?_ ‖y i‖
      ((hin i hi).trans_lt (lt_min_iff.mp ht).2) y hy'
      (fun j hj ↦ hmax j (Finset.mem_erase.mp hj).2) ?_ hnext
    · rw [Finset.card_erase_of_mem hi]; omega
    intro j hj hj'
    by_cases hji : j = i
    · subst j; exact le_rfl
    exact (hin i hi).trans (hout j hj fun hjs ↦ hj' (Finset.mem_erase.mpr ⟨hji,hjs⟩))

end Angular

open Angular

/-- A common readout from only the minimum-radius circles. As for an actual
corrected flag, the rank cap here is on the punctured neighbourhood. Neither
a Cauchy estimate along rays nor a pivot at the crossing is given. -/
theorem uniform_inverse_of_minimum
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d)
    (ho : MinimumOscillation A E) :
    ∃ (L : W →ₗ[ℂ] (Fin d → ℂ)) (C : ℝ), 0 < C ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ := by
  let u := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) := Ultrafilter.of_le _
  have ht := (anchor_tendsto A).mono_left hu
  have hh : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y ∧
      ∀ᶠ z in 𝓝 y, finrank ℂ (E z) ≤ d := by
    have hop : IsOpen (regularAxes A) := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hv,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp hd).eventually_nhds] with y hy hyA hm
    exact ⟨hy,(hop.eventually_mem hyA).mp hm⟩
  have h := rank_ultra (l := u) (U := fun t ↦ E (freeze A t 0)) (ht.eventually hd)
  obtain ⟨a,ha⟩ := exists_readout _ h
  obtain ⟨C,hC,hb⟩ := uniform_inverse (readout a d) ha
  obtain ⟨B,hB,R,hR,hrel⟩ := release ho hh (readout a d) A.card (C := C+1) (by positivity)
  have htR : ∀ᶠ t in (u : Filter ℝ), t ∈ Set.Ioo 0 R := hu (Ioo_mem_nhdsGT hR)
  obtain ⟨t,hbt,hht,ht0,htr⟩ := (hb.and ((ht.eventually hh).and htR)).exists
  refine ⟨readout a d,B,hB,?_⟩
  have hc : Continuous (freeze A t) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ A <;> simp only [freeze,hi,ite_true,ite_false] <;> fun_prop
  have he := reads_near (show Reads (readout a d) C (E (freeze A t 0)) from hbt) hht.1 (lt_add_one C)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto 0).eventually (hht.2.mp he)),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : Cn n) ht0),self_mem_nhdsWithin] with y hy hy' hyA
  refine hrel A (Finset.Subset.refl _) le_rfl t htr y ⟨ball_subset_ball htr.le hy',hyA⟩
    (fun j _ ↦ ?_) (fun _ hj hj' ↦ (hj' hj).elim) hy
  rw [mem_ball,dist_zero_right] at hy'
  exact (norm_le_pi_norm y j).trans hy'.le

/-- The analytic frame spans the actual cluster plane at the crossing. The
chosen readout expresses every punctured vector in the moving basis, so the
closed incidence relation persists even for unbounded changes of basis. -/
theorem germs_of_minimum
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d)
    (ho : MinimumOscillation A E) :
    ∃ u : Cn n → Fin d → W, AnalyticAt ℂ u 0 ∧ LinearIndependent ℂ (u 0) ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y := by
  obtain ⟨L,C,_,hb⟩ := uniform_inverse_of_minimum hv hd ho
  obtain ⟨u,hu,hu0,_,he⟩ := germs_of_subpole L hv (ε := 0) (C := C) zero_lt_one (by
    simpa only [neg_zero,Real.rpow_zero,mul_one] using hb)
  refine ⟨u,hu,hu0,le_antisymm ?_ ?_,he.mono fun _ h ↦ h.2.2⟩
  · have := (anchor_tendsto A).neBot
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span ?_)
    intro U hU
    apply Eventually.frequently
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds
      ((analyticAt_pi_iff.mp hu i).continuousAt.preimage_mem_nhds hU)] with y hy hyU
    refine ⟨u y i,hyU,?_⟩
    rw [← hy.2.2]
    exact Submodule.subset_span (Set.mem_range_self i)
  · let R : W × (Fin d → W) → W := fun p ↦ (∑ i, L p.1 i • p.2 i) - p.1
    have hR : Continuous R := by
      have hL := L.continuous_of_finiteDimensional
      unfold R
      fun_prop
    refine Submodule.span_le.mpr ?_
    intro v h
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨L v,sub_eq_zero.mp ?_⟩
    change R (v,u 0) = 0
    by_contra hn
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hR.continuousAt.eventually_ne hn)
    have hnear : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), u y ∈ V :=
      mem_nhdsWithin_of_mem_nhds (hu.continuousAt.preimage_mem_nhds hV)
    obtain ⟨y,⟨w,hw,hwy⟩,hy,hyV⟩ := ((h U hU).and_eventually (he.and hnear)).exists
    apply hUV (show (w,u y) ∈ U ×ˢ V from ⟨hw,hyV⟩)
    rw [← hy.2.2] at hwy
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hwy
    have hc : L (∑ i, c i • u y i) = c := by
      simp only [map_sum,map_smul,hy.1]
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin d)).sum_repr c
    simp only [R,hc,sub_self]

/-- The minimum-circle test leaves exactly the expected number of limiting directions. -/
theorem finrank_limitSpan_of_minimum
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d)
    (ho : MinimumOscillation A E) : finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = d := by
  obtain ⟨u,_,hi,he,_⟩ := germs_of_minimum hv hd ho
  rw [← he,finrank_span_eq_card hi,Fintype.card_fin]

/-- A common Plücker chart for every nearby punctured frame and its actual
cluster plane, without a radial Cauchy condition or a prescribed pivot. -/
theorem exists_minimum_plucker {m : ℕ} (b : Basis (Fin m) ℂ W)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d)
    (ho : MinimumOscillation A E) :
    ∃ (u : Cn n → Fin d → W) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  obtain ⟨u,hu,hi,hl,he⟩ := germs_of_minimum hv hd ho
  obtain ⟨a,ha,hk,he'⟩ := exists_plucker_of_analytic_span b hu hi he
  exact ⟨u,a,hu,hl,ha,hk,he'⟩

/-! ### A two-edge test for a removable plane

Only a vector through one prescribed value on a *one-dimensional annulus*
is needed, not a simultaneous choice of bases or of a transverse projection.
The ratio `q` may depend on the vector, the tested point and the tolerance.
Both edge norms are compared with `q` times the initial norm. -/

/-- For each shortest coordinate, interpolate each vector by an analytic
section along an annulus. Its outer and inner boundary norms must be small
relative to the width factor `q`, not necessarily bounded as the point moves. -/
def AnnularLifts (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W) : Prop :=
  ∀ i ∈ A, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n),
    (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) → ∀ v ∈ E y, ∃ (q : ℝ) (f : ℂ → W),
      8 ≤ q ∧ f (y i) = v ∧
      (∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) →
        AnalyticAt ℂ f z ∧ f z ∈ E (Function.update y i z)) ∧
      ∀ z : ℂ, ‖z‖ = ‖y i‖/q ∨ ‖z‖ = q*‖y i‖ → ‖f z‖ ≤ q * ε * ‖v‖

/-- No angular continuity of the planes is assumed in the two-edge test. -/
theorem AnnularLifts.minimum (hl : AnnularLifts A E) : MinimumOscillation A E := by
  intro i hi ε hε
  filter_upwards [hl i hi (ε/32) (by positivity),self_mem_nhdsWithin] with y hy hyA hm v hv
  obtain ⟨q,f,hq,hf,ha,hb⟩ := hy hm v hv
  have hp : 0 < q := by linarith
  have hr := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hi)
  have hr' : ‖(‖y i‖ : ℂ)‖ = ‖y i‖ := by simp
  have hmid : ‖(‖y i‖ : ℂ)‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    rw [hr']
    refine ⟨(div_le_iff₀ hp).mpr ?_,?_⟩ <;>
      linarith only [hr,mul_le_mul_of_nonneg_right hq hr.le]
  refine ⟨f (‖y i‖ : ℂ),(ha _ hmid).2,?_⟩
  have h := midcircle_bound hr hq (fun z hz ↦ (ha z hz).1) hb hr' (b := y i) rfl
  rw [hf] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

/-- Necessity of the annular test. Normalized analytic columns give an actual
lift of *each* input vector by keeping its readout fixed along the disc. For
this direction `q` even depends only on the tolerance, not the input vector. -/
theorem annularLifts_of_limitSpan
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) ≤ d) :
    AnnularLifts A E := by
  let := FiniteDimensional.complete ℂ W
  obtain ⟨a,hi⟩ := exists_readout _ hd
  let L := readout a d
  obtain ⟨C,_,hc⟩ := uniform_inverse L hi
  obtain ⟨u,hu,_,_,he⟩ := germs_of_subpole L hv (ε := 0) (C := C)
    zero_lt_one (by simpa only [neg_zero,Real.rpow_zero,mul_one] using hc)
  let K := (∑ j, ‖u 0 j‖) + 1
  have ht := tendsto_finsetSum (s := Finset.univ) fun j _ ↦
    (analyticAt_pi_iff.mp hu j).continuousAt.tendsto.norm
  have hn : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), AnalyticAt ℂ u y ∧ (∑ j, ‖u y j‖) < K :=
    mem_nhdsWithin_of_mem_nhds (hu.eventually_analyticAt.and (ht.eventually_lt_const (lt_add_one _)))
  obtain ⟨R,hR,hall⟩ := Metric.mem_nhdsWithin_iff.mp (he.and hn)
  intro i hiA ε hε
  let q := max 8 (‖L.toContinuousLinearMap‖ * K / ε)
  have hq : 8 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hK : ‖L.toContinuousLinearMap‖ * K ≤ q * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : Cn n)
    (show 0 < R/q by positivity)),self_mem_nhdsWithin] with y hy hyr hyA _ v hv'
  rw [mem_ball,dist_zero_right,lt_div_iff₀' hq0] at hyr
  have hρ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hiA)
  let ψ : ℂ → Cn n := Function.update y i
  have hm (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖)) :
      ψ z ∈ ball (0 : Cn n) R ∩ regularAxes A := by
    constructor
    · rw [mem_ball,dist_zero_right,pi_norm_lt_iff hR]
      intro j
      by_cases hj : j = i
      · subst j; simp only [ψ,Function.update_self]
        exact hz.2.trans_lt ((mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) hq0.le).trans_lt hyr)
      simp only [ψ,Function.update_of_ne hj]
      exact (norm_le_pi_norm y j).trans_lt (by
        linarith only [hyr,norm_nonneg y,mul_le_mul_of_nonneg_right hq (norm_nonneg y)])
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases hji : j = i
      · subst j; simp only [ψ,Function.update_self]
        exact norm_pos_iff.mp ((div_pos hρ hq0).trans_le hz.1)
      rw [show ψ z j = y j from Function.update_of_ne hji _ _]
      exact Finset.prod_ne_zero_iff.mp hyA j hj
  let f : ℂ → W := fun z ↦ ∑ j, L v j • u (ψ z) j
  refine ⟨q,f,hq,?_,?_,?_⟩
  · rw [← hy.2.2] at hv'
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv'
    have heq : L (∑ j, c j • u y j) = c := by
      simp only [map_sum,map_smul,hy.1]
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℂ (Fin d)).sum_repr c
    simp only [f,ψ,heq,Function.update_eq_self]
  · intro z hz
    obtain ⟨hs,ha,_⟩ := hall (hm z hz)
    have hψ : AnalyticAt ℂ ψ z := by
      apply analyticAt_pi_iff.mpr
      intro j
      by_cases hji : j = i
      · subst j; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hji]; exact analyticAt_const
    constructor
    · have hsum := Finset.analyticAt_sum (f := fun j ↦ (L v j) •
          (fun w ↦ u (ψ w) j)) Finset.univ (c := z) fun j _ ↦
          ((analyticAt_pi_iff.mp ha j).comp hψ).const_smul
      simpa only [f,← Finset.sum_apply,Pi.smul_apply,Finset.sum_fn] using hsum
    · change f z ∈ E (ψ z)
      rw [← hs.2.2]
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨L v,rfl⟩
  intro z hz
  have hle : ‖y i‖/q ≤ q*‖y i‖ := by
    apply (div_le_iff₀ hq0).mpr
    have h1 : 1 ≤ q := by linarith
    exact le_trans (le_mul_of_one_le_left hρ.le h1) (le_mul_of_one_le_right (by positivity) h1)
  have hz' : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    rcases hz with h|h <;> rw [h]
    · exact ⟨le_rfl,hle⟩
    · exact ⟨hle,le_rfl⟩
  have hs := (hall (hm z hz')).2.2
  calc
    ‖f z‖ ≤ ∑ j, ‖L v j • u (ψ z) j‖ := norm_sum_le _ _
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖v‖ * ∑ j, ‖u (ψ z) j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (L v) j).trans
        (L.toContinuousLinearMap.le_opNorm v)) (norm_nonneg _)
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖v‖ * K := mul_le_mul_of_nonneg_left hs.le (by positivity)
    _ ≤ q * ε * ‖v‖ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hK (norm_nonneg v)

/-- The expected cluster rank is exactly the two-edge interpolation test.
The hypotheses refer only to the analytic family away from the crossing. -/
theorem finrank_limitSpan_iff_annularLifts
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d) :
    finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = d ↔ AnnularLifts A E :=
  ⟨fun h ↦ annularLifts_of_limitSpan hv h.le,fun h ↦ finrank_limitSpan_of_minimum hv hd h.minimum⟩

/-- Checking only minimum coordinates is both necessary and sufficient. -/
theorem finrank_limitSpan_iff_minimum
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d) :
    finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = d ↔ MinimumOscillation A E :=
  ⟨fun h ↦ (annularLifts_of_limitSpan hv h.le).minimum,finrank_limitSpan_of_minimum hv hd⟩

/-- Testing all normal circles allows the upper rank bound to be restricted to
positive radii; the diagonal release theorem then applies unchanged. -/
theorem uniform_inverse_of_oscillation
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) :
    ∃ (L : W →ₗ[ℂ] (Fin d → ℂ)) (C : ℝ), 0 < C ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), ∀ v ∈ E y, ‖v‖ ≤ C * ‖L v‖ :=
  uniform_inverse_of_minimum hv (rank_of_oscillation ho hd) ho.minimum

theorem germs_of_oscillation
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) :
    ∃ u : Cn n → Fin d → W, AnalyticAt ℂ u 0 ∧ LinearIndependent ℂ (u 0) ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y :=
  germs_of_minimum hv (rank_of_oscillation ho hd) ho.minimum

theorem finrank_limitSpan_of_oscillation
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) : finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = d :=
  finrank_limitSpan_of_minimum hv (rank_of_oscillation ho hd) ho.minimum

theorem exists_oscillation_plucker {m : ℕ} (b : Basis (Fin m) ℂ W)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    (hd : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E (radialPart A y)) ≤ d)
    (ho : CircleOscillation A E) :
    ∃ (u : Cn n → Fin d → W) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a :=
  exists_minimum_plucker b hv (rank_of_oscillation ho hd) ho.minimum

/-! ### Analytic sections from a moving logarithmic window

The projection used on an annulus may depend on the annulus. Only the
corrected planes are single-valued. In particular we never differentiate
the principal logarithm, or the changes of marking on its branch cut. -/

/-- Interpolate a vector on one annulus by freezing its coordinates. The
inverse estimate need not hold on any larger annulus. Local Cramer solutions
agree by uniqueness, even on the two boundary circles. -/
theorem exists_annular_interpolant (y : Cn n) (i : Fin n) {r R : ℝ}
    (hy : ‖y i‖ ∈ Set.Icc r R) (L : W →ₗ[ℂ] (Fin d → ℂ)) (C : ℝ)
    (hv : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → HasColumns E d (Function.update y i z))
    (hd : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → ∀ᶠ x in 𝓝 (Function.update y i z),
      finrank ℂ (E x) ≤ d)
    (hr : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → ∀ u ∈ E (Function.update y i z), ‖u‖ ≤ C * ‖L u‖)
    {v : W} (he : v ∈ E y) :
    ∃ f : ℂ → W, f (y i) = v ∧ ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R →
      AnalyticAt ℂ f z ∧ f z ∈ E (Function.update y i z) ∧ L (f z) = L v ∧
        ‖f z‖ ≤ C * ‖L v‖ := by
  let ψ : ℂ → Cn n := Function.update y i
  let u := fun x ↦ Classical.epsilon fun w ↦ w ∈ E x ∧ L w = L v
  have hu (z : ℂ) (hz : ‖z‖ ∈ Set.Icc r R) :
      AnalyticAt ℂ u (ψ z) ∧ u (ψ z) ∈ E (ψ z) ∧ L (u (ψ z)) = L v :=
    reads_normalized (show Reads L C (E (ψ z)) from hr z hz) (hv z hz) (hd z hz) (L v)
  refine ⟨u ∘ ψ,?_,fun z hz ↦ ?_⟩
  · have h := (hu (y i) hy).2
    have h' : ψ (y i) = y := Function.update_eq_self _ _
    apply sub_eq_zero.mp
    apply (show Reads L C (E (ψ (y i))) from hr _ hy).injective
    · exact (E _).sub_mem h.1 (by rwa [h'])
    · rw [map_sub,Function.comp_apply,h.2,sub_self]
  · have ha : AnalyticAt ℂ ψ z := by
      apply analyticAt_pi_iff.mpr
      intro j
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hj]; exact analyticAt_const
    obtain ⟨hu',hm,hl⟩ := hu z hz
    refine ⟨hu'.comp ha,hm,hl,?_⟩
    exact (hr z hz _ hm).trans_eq (by rw [hl])

variable {M : Model W} {B : Flag M} {p : ℤ}

/-- One system of coordinates controls small horizontal discs through a fixed
marked flag, even after an arbitrary small perturbation at each evaluation
point. The perturbations need not be continuous or mutually compatible. -/
theorem horizontal_disc_readout (B : Flag M) (p : ℤ) :
    ∃ (L : W →ₗ[ℂ] (Fin (stepRank B p) → ℂ)) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ G : ℂ → Flag M, G 0 = B →
      (∀ u : ℂ, ‖u‖ ≤ 1 → Horizontal (fun z ↦ (G z).fil) u) →
      ∀ t : ℂ, ‖t‖ ≤ δ → ∀ k : W →L[ℂ] W, ‖k - ContinuousLinearMap.id ℂ W‖ ≤ δ →
        ∀ v : W, k v ∈ (G t).fil p → ‖v‖ ≤ C * ‖L v‖ := by
  let proj := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  let e := (finBasis ℂ (B.fil p)).equivFun
  let L := e.toLinearMap.comp proj
  let T := ((B.fil p).subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  let C := ‖T‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hB : Reads L C (B.fil p) := by
    intro v hv
    have ht : T (L v) = v := by
      change (e.symm (e (proj v)) : W) = v
      rw [LinearEquiv.symm_apply_apply]
      exact B.P_eq hv
    exact (le_of_eq (congrArg norm ht.symm)).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _)) (norm_nonneg _)))
  obtain ⟨a,ha,hgap⟩ := choose_gap L hc
  obtain ⟨b,hb,hpert⟩ := choose_gap L (show 0 < C+1 by positivity)
  have hn : {Q : Flag M | dist (Q.P p) (B.P p) < a} ∈ 𝓝 B :=
    (Flag.continuous_P p).continuousAt.preimage_mem_nhds (ball_mem_nhds _ ha)
  obtain ⟨r,hr,hnear⟩ := horizontal_disc_near hn
  refine ⟨L,C+1+1,min r b,by positivity,lt_min hr hb,?_⟩
  intro G hG hhor t ht k hk v hv
  have hdist : dist ((G t).P p) (B.P p) < a :=
    hnear.self_of_nhds G hG hhor t (ht.trans (min_le_left _ _))
  have hg : Reads L (C+1) ((G t).fil p) := by
    refine (hgap _ _ hB ?_).1
    intro w hw
    refine ⟨B.P p w,B.P_mem p w,?_⟩
    rw [dist_comm,dist_eq_norm] at hdist
    have h := ((B.P p - (G t).P p).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg w))
    rwa [sub_apply,(G t).P_eq hw] at h
  let P := ((G t).fil p).comap k.toLinearMap
  refine (hpert P _ hg ?_).1 v hv
  intro w hw
  exact ⟨k w,hw,((k - ContinuousLinearMap.id ℂ W).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hk.trans (min_le_right _ _)) (norm_nonneg _))⟩

/-- A single trip around the annulus fits inside the small horizontal disc.
This is a norm bound, not a claim of holomorphicity of the logarithm there. -/
theorem log_window_bound {a z : ℂ} {q c δ : ℝ} (ha : 0 < ‖a‖) (hq : 0 < q)
    (hc : 0 < c) (hδ : Real.log q + Real.pi ≤ δ * c)
    (hz : ‖z‖ ∈ Set.Icc (‖a‖/q) (q*‖a‖)) : ‖Complex.log (z/a) / (c : ℂ)‖ ≤ δ := by
  have hl : q⁻¹ ≤ ‖z/a‖ := by
    rw [norm_div,le_div_iff₀ ha,inv_mul_eq_div]
    exact hz.1
  have hu : ‖z/a‖ ≤ q := by rw [norm_div,div_le_iff₀ ha]; exact hz.2
  have hb : |Real.log ‖z/a‖| ≤ Real.log q := by
    refine abs_le.mpr ⟨?_,Real.log_le_log ((inv_pos.mpr hq).trans_le hl) hu⟩
    rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hq) hl
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,div_le_iff₀ hc]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_re,Complex.log_im]
  exact (add_le_add hb (Complex.abs_arg_le_pi _)).trans hδ

/-- Pointwise data on logarithmic windows through a shortest normal coordinate.
The horizontal disc has been recentered at `B`. Its change of coordinates `g`
is fixed on this window only. Replacing `g` by `k ∘ g` at `z` must send the
corrected step into the indicated filtration step. There is no assumption of
analyticity in `z` on these representatives, no prescribed pivot and no
assumption on the limit of the corrected planes. The condition number of `g`
may diverge, provided it can be made small relative to the window ratio. -/
def LogDiscWindows (A : Finset (Fin n)) (E : Cn n → Submodule ℂ W) (B : Flag M) (p : ℤ) : Prop :=
  ∀ i ∈ A, ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → ∀ K : ℝ, 0 < K →
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
      ∃ (q c : ℝ) (g : W ≃ₗ[ℂ] W) (G : ℂ → Flag M),
        8 ≤ q ∧ q * ‖y i‖ < R ∧ 0 < c ∧ Real.log q + Real.pi ≤ δ * c ∧
        K * (‖g.symm.toLinearMap.toContinuousLinearMap‖ * ‖g.toLinearMap.toContinuousLinearMap‖) ≤ q ∧
        G 0 = B ∧ (∀ u : ℂ, ‖u‖ ≤ 1 → Horizontal (fun t ↦ (G t).fil) u) ∧
        ∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) →
          ∃ k : W →L[ℂ] W, ‖k - ContinuousLinearMap.id ℂ W‖ ≤ δ ∧
            ∀ v ∈ E (Function.update y i z), k (g v) ∈ (G (Complex.log (z/y i)/(c : ℂ))).fil p

/-- Choose the projection after choosing the window. It works simultaneously
on all its fibres, with a controlled cost relative to every input vector. -/
theorem LogDiscWindows.readouts (h : LogDiscWindows A E B p) {i : Fin n} (hi : i ∈ A)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
      ∃ (q : ℝ) (D : W →ₗ[ℂ] (Fin (stepRank B p) → ℂ)) (H : ℝ), 8 ≤ q ∧ q * ‖y i‖ < R ∧
        (∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) →
          ∀ v ∈ E (Function.update y i z), ‖v‖ ≤ H * ‖D v‖) ∧
        ∀ v : W, H * ‖D v‖ ≤ q * ε * ‖v‖ := by
  obtain ⟨L,C,δ,hC,hδ,hL⟩ := horizontal_disc_readout B p
  let K := C * (‖L.toContinuousLinearMap‖ + 1) / ε
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [h i hi δ hδ R hR K hK,self_mem_nhdsWithin] with y hy hyA hm
  obtain ⟨q,c,g,G,hq,hqR,hc,hlog,hcond,hG,hh,hk⟩ := hy hm
  have hq' : 0 < q := by linarith only [hq]
  have ha := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hi)
  let a := g.symm.toLinearMap.toContinuousLinearMap
  let b := g.toLinearMap.toContinuousLinearMap
  refine ⟨q,L.comp g.toLinearMap,‖a‖ * C,hq,hqR,?_,?_⟩
  · intro z hz v hv
    obtain ⟨k,hkl,hkv⟩ := hk z hz
    have hu := hL G hG hh _ (log_window_bound ha hq' hc hlog hz) k hkl (g v) (hkv v hv)
    have hv' : a (g v) = v := g.symm_apply_apply v
    calc
      ‖v‖ = ‖a (g v)‖ := congrArg norm hv'.symm
      _ ≤ ‖a‖ * ‖g v‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C * ‖L (g v)‖) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  intro v
  have ht : C * (‖L.toContinuousLinearMap‖ + 1) * (‖a‖ * ‖b‖) ≤ q * ε := by
    apply (div_le_iff₀ hε).mp
    rw [mul_div_right_comm]
    exact hcond
  have hb : ‖L (g v)‖ ≤ (‖L.toContinuousLinearMap‖ + 1) * (‖b‖ * ‖v‖) :=
    (L.toContinuousLinearMap.le_opNorm (g v)).trans
      (mul_le_mul (le_of_lt (lt_add_one _)) (b.le_opNorm v) (norm_nonneg _) (by positivity))
  calc
    ‖a‖ * C * ‖L (g v)‖ ≤ ‖a‖ * C * ((‖L.toContinuousLinearMap‖ + 1) * (‖b‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * (‖L.toContinuousLinearMap‖ + 1) * (‖a‖ * ‖b‖) * ‖v‖ := by ring
    _ ≤ q * ε * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- Even the upper rank bound on the punctured set follows from the windows.
Only one shortest coordinate is used at each point. -/
theorem LogDiscWindows.eventually_finrank_le (h : LogDiscWindows A E B p) (hA : A.Nonempty) :
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ stepRank B p := by
  filter_upwards [(eventually_all_finite A.finite_toSet).mpr fun i hi ↦
    h.readouts hi zero_lt_one zero_lt_one] with y hy
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image (fun j ↦ ‖y j‖) hA
  obtain ⟨q,D,H,hq,_,hr,_⟩ := hy i hi hmin
  have hq' : 0 < q := by linarith only [hq]
  have hm : ‖y i‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    refine ⟨(div_le_iff₀ hq').mpr ?_,?_⟩ <;>
      linarith only [norm_nonneg (y i),mul_le_mul_of_nonneg_right hq (norm_nonneg (y i))]
  have hread := hr _ hm
  rw [Function.update_eq_self] at hread
  have hinj : Function.Injective (D.comp (E y).subtype) := by
    intro v w he
    apply Subtype.ext
    exact sub_eq_zero.mp ((show Reads D H (E y) from hread).injective _
      ((E y).sub_mem v.property w.property) (by rw [map_sub]; exact sub_eq_zero.mpr he))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The analytic vector on the annulus is an output. It is constructed in
the corrected planes on the punctured base, not by descending a branch of a
logarithm. No upper rank hypothesis is used. -/
theorem LogDiscWindows.annularLifts (h : LogDiscWindows A E B p)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E (stepRank B p) y) :
    AnnularLifts A E := by
  intro i hi ε hε
  have hd := h.eventually_finrank_le ⟨i,hi⟩
  have hop : IsOpen (regularAxes A) := isOpen_ne_fun (by fun_prop) continuous_const
  have hn : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n),
      ∀ᶠ x in 𝓝 y, finrank ℂ (E x) ≤ stepRank B p := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp hd).eventually_nhds] with y hy hh
    exact (hop.eventually_mem hy).mp hh
  obtain ⟨R,hR,hall⟩ := Metric.mem_nhdsWithin_iff.mp (hv.and hn)
  filter_upwards [h.readouts hi hR hε,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : Cn n) hR)] with y hy hyA hyR hm v hev
  obtain ⟨q,D,H,hq,hqR,hr,hD⟩ := hy hm
  have hq' : 0 < q := by linarith only [hq]
  have ha := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hi)
  have hmid : ‖y i‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    refine ⟨(div_le_iff₀ hq').mpr ?_,?_⟩ <;>
      linarith only [ha,mul_le_mul_of_nonneg_right hq ha.le]
  have hs (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖)) :
      Function.update y i z ∈ ball (0 : Cn n) R ∩ regularAxes A := by
    constructor
    · rw [mem_ball,dist_zero_right,pi_norm_lt_iff hR]
      intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact hz.2.trans_lt hqR
      rw [Function.update_of_ne hj]
      exact (norm_le_pi_norm y j).trans_lt (by simpa [mem_ball] using hyR)
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases he : j = i
      · subst j; rw [Function.update_self]; exact norm_pos_iff.mp ((div_pos ha hq').trans_le hz.1)
      rw [Function.update_of_ne he]; exact Finset.prod_ne_zero_iff.mp hyA j hj
  obtain ⟨f,hf,hf'⟩ := exists_annular_interpolant y i hmid D H
    (fun z hz ↦ (hall (hs z hz)).1) (fun z hz ↦ (hall (hs z hz)).2) hr hev
  refine ⟨q,f,hq,hf,fun z hz ↦ ⟨(hf' z hz).1,(hf' z hz).2.1⟩,?_⟩
  intro z hz
  have hz' : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    rcases hz with hz|hz <;> rw [hz]
    · exact ⟨le_rfl,hmid.1.trans hmid.2⟩
    · exact ⟨hmid.1.trans hmid.2,le_rfl⟩
  exact (hf' z hz').2.2.2.trans (hD v)

/-- Preservation of the rank of this filtration step, not just of the
ambient bundle. At least one component must actually meet the origin. -/
theorem LogDiscWindows.finrank_limitSpan (h : LogDiscWindows A E B p) (hA : A.Nonempty)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E (stepRank B p) y) :
    finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = stepRank B p :=
  finrank_limitSpan_of_minimum hv (h.eventually_finrank_le hA) (h.annularLifts hv).minimum

/-- Analytic Plücker coordinates at the crossing agreeing with every
punctured basis. This does not produce a global algebraic section. -/
theorem LogDiscWindows.exists_plucker (h : LogDiscWindows A E B p) (hA : A.Nonempty)
    {m : ℕ} (b : Basis (Fin m) ℂ W)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E (stepRank B p) y) :
    ∃ (u : Cn n → Fin (stepRank B p) → W) (a : Fin (stepRank B p) → Fin m), AnalyticAt ℂ u 0 ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin (stepRank B p) → W, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a :=
  exists_minimum_plucker b hv (h.eventually_finrank_le hA) (h.annularLifts hv).minimum

/-- A bounded holomorphic relative gauge on the unit logarithmic disc suffices.
The central condition number may have arbitrary subpower growth in the inverse
of the shortest radius. The scale `c` is at least half the logarithmic depth.
Only incidence is required on the cover: no single-valuedness of `G` or `J`
with respect to deck transformations is assumed. -/
theorem logDiscWindows_of_bounded_gauges
    (h : ∀ i ∈ A, ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
        ∃ (c : ℝ) (g : W ≃ₗ[ℂ] W) (G : ℂ → Flag M) (J : ℂ → W →L[ℂ] W),
          -Real.log ‖y i‖ ≤ 2*c ∧
          ‖g.symm.toLinearMap.toContinuousLinearMap‖ * ‖g.toLinearMap.toContinuousLinearMap‖ ≤
            Real.exp (η * (-Real.log ‖y i‖)) ∧
          G 0 = B ∧ (∀ u : ℂ, ‖u‖ ≤ 1 → Horizontal (fun t ↦ (G t).fil) u) ∧
          J 0 = ContinuousLinearMap.id ℂ W ∧ DifferentiableOn ℂ J (ball 0 1) ∧
          (∀ u ∈ ball (0 : ℂ) 1, ‖J u - J 0‖ ≤ D) ∧
          ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ E (Function.update y i (y i * Complex.exp (c*u))),
            J u (g v) ∈ (G u).fil p) :
    LogDiscWindows A E B p := by
  intro i hi δ hδ R hR K hK
  obtain ⟨D,hD,hdata⟩ := h i hi
  let γ := min (1/2 : ℝ) (min δ (δ/D))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ1 : γ ≤ 1/2 := min_le_left _ _
  have hγδ : γ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hγD : D * γ ≤ δ := (le_div_iff₀' hD).mp ((min_le_right _ _).trans (min_le_right _ _))
  let η := γ/8
  have hη : 0 < η := by unfold η; positivity
  let s := fun y : Cn n ↦ -Real.log ‖y i‖
  have ht : Tendsto (fun y : Cn n ↦ y i) (𝓝[regularAxes A] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_apply i).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Finset.prod_ne_zero_iff.mp hy i hi
  have hs : Tendsto s (𝓝[regularAxes A] 0) atTop := by
    have hl := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp ht)
    exact tendsto_atTop.mpr fun a ↦ (hl.eventually (eventually_le_atBot (-a))).mono
      fun _ hy ↦ le_neg.mpr hy
  have hs' := hs.const_mul_atTop hη
  filter_upwards [hdata η hη,self_mem_nhdsWithin,hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop (-2 * Real.log R)),
    hs'.eventually (eventually_ge_atTop Real.pi),
    (Real.tendsto_exp_atTop.comp hs').eventually (eventually_ge_atTop K),
    (Real.tendsto_exp_atTop.comp (hs.const_mul_atTop (show 0 < 2*η by positivity))).eventually
      (eventually_ge_atTop 8)] with y hy hyA hsy hRy hπy hKy h8y hm
  obtain ⟨c,g,G,J,hc,hcond,hG,hh,hJ,ha,hb,hmem⟩ := hy hm
  change s y ≤ 2*c at hc
  have hc' : 0 < c := by linarith only [hc,hsy]
  have hrad := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hi)
  let q := Real.exp (2*η*s y)
  have hq : 0 < q := Real.exp_pos _
  have hlog : Real.log q + Real.pi ≤ γ*c := by
    rw [show q = _ from rfl,Real.log_exp]
    have hh' := mul_le_mul_of_nonneg_left hc hγ.le
    unfold η at hπy ⊢
    linarith only [hh',hπy,mul_pos hγ hsy]
  refine ⟨q,c,g,G,h8y,?_,hc',hlog.trans (mul_le_mul_of_nonneg_right hγδ hc'.le),?_,hG,hh,?_⟩
  · calc
      q * ‖y i‖ = Real.exp (2*η*s y + Real.log ‖y i‖) := by
        rw [Real.exp_add,Real.exp_log hrad]
      _ < Real.exp (Real.log R) := by
        apply Real.exp_lt_exp.mpr
        have hle := mul_le_mul_of_nonneg_right hγ1 hsy.le
        rw [show Real.log ‖y i‖ = -s y by simp [s] ]
        unfold η
        linarith only [hle,hRy,hsy]
      _ = R := Real.exp_log hR
  · calc
      _ ≤ Real.exp (η*s y) * Real.exp (η*s y) :=
        mul_le_mul hKy hcond (by positivity) (Real.exp_pos _).le
      _ = q := by rw [← Real.exp_add,← two_mul,← mul_assoc]
  intro z hz
  let t := Complex.log (z/y i) / (c : ℂ)
  have ht' : ‖t‖ ≤ γ := log_window_bound hrad hq hc' hlog hz
  have htin : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right]; exact ht'.trans_lt (by linarith only [hγ1])
  refine ⟨J t,?_,?_⟩
  · have hm' : Set.MapsTo J (ball 0 1) (closedBall (J 0) D) := fun u hu ↦
      mem_closedBall.mpr (by rw [dist_eq_norm]; exact hb u hu)
    have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball ha hm' htin
    rw [dist_zero_right,div_one,dist_eq_norm,hJ] at he
    exact he.trans ((mul_le_mul_of_nonneg_left ht' hD.le).trans hγD)
  have hne := norm_pos_iff.mp hrad
  have hz' := norm_pos_iff.mp ((div_pos hrad hq).trans_le hz.1)
  have he : y i * Complex.exp (c*t) = z := by
    unfold t
    rw [mul_div_cancel₀ _ (show (c : ℂ) ≠ 0 by exact_mod_cast hc'.ne'),
      Complex.exp_log (div_ne_zero hz' hne),mul_div_cancel₀ _ hne]
  have hstep := hmem t htin
  rw [he] at hstep
  exact hstep

end Higgs.Plucker.Transverse

namespace Higgs.Plucker

/-! ## Maximal minors and quantitative local charts

Unlike a choice of a nonvanishing minor alone, a maximal minor gives an
inverse estimate independent of the subspace. The row list is frozen at
one centre, not chosen anew at every point of its neighbourhood. -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {m n : ℕ}

/-- Maximize over ordered minors, including in rank zero. The selected
columns are distinct, and every normalized minor has norm at most one. -/
theorem exists_maximal_minor (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    (hv : LinearIndependent ℂ v) :
    ∃ a : Fin n → Fin m, Function.Injective a ∧ minor b v a ≠ 0 ∧
      ∀ k, ‖minor b v k / minor b v a‖ ≤ 1 := by
  obtain ⟨j,hj⟩ := exists_minor b hv
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖minor b v k‖)
    ⟨j,Finset.mem_univ _⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (ha j (Finset.mem_univ _))
  have hn := norm_pos_iff.mp hp
  refine ⟨a,?_,hn,fun k ↦ ?_⟩
  · intro i l he
    by_contra h
    apply hn
    unfold minor
    exact Matrix.det_zero_of_column_eq h fun r ↦ by simp only [Matrix.of_apply,he]
  · rw [norm_div,div_le_one hp]
    exact ha k (Finset.mem_univ _)

/-- Reconstruction on the entire row space, from only the single exchanges.
This also applies to the image under an overcomplete list of observations. -/
theorem coord_eq_sum_exchanges (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    {a : Fin n → Fin m} (ha : minor b v a ≠ 0) {w : V}
    (hw : w ∈ Submodule.span ℂ (Set.range v)) (k : Fin m) :
    b.coord k w = ∑ i, (minor b v (Function.update a i k) / minor b v a) * b.coord (a i) w := by
  let A := Matrix.of fun l j ↦ b.coord (a j) (v l)
  let d := fun l ↦ b.coord k (v l)
  let r := fun i ↦ minor b v (Function.update a i k) / minor b v a
  let f : V →ₗ[ℂ] ℂ := b.coord k - ∑ i, r i • b.coord (a i)
  have hs : Submodule.span ℂ (Set.range v) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change f (v l) = 0
    simp only [f,LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply]
    change d l = ∑ i, r i * b.coord (a i) (v l)
    simp only [r,minor_update,div_mul_eq_mul_div,← Finset.sum_div]
    change d l = (∑ i, A.cramer d i * A l i) / A.det
    simp_rw [mul_comm (A.cramer d _) _]
    have hA : A.det ≠ 0 := ha
    rw [← Matrix.mulVec_apply_eq_sum,Matrix.mulVec_cramer,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hA]
  have hz := LinearMap.mem_ker.mp (hs hw)
  simp only [f,LinearMap.sub_apply,sub_eq_zero,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,r] at hz
  exact hz

/-- A quantitative inverse in the supremum norm of the ambient coordinates.
The loss is the rank times the exchange bound, not the number of ambient rows. -/
theorem norm_le_pivot_of_exchanges (b : Basis (Fin m) ℂ V) {v : Fin n → V}
    {a : Fin n → Fin m} (ha : minor b v a ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i k, ‖minor b v (Function.update a i k) / minor b v a‖ ≤ C)
    {w : V} (hw : w ∈ Submodule.span ℂ (Set.range v)) :
    ‖b.equivFun w‖ ≤ (n : ℝ) * (C * ‖fun i ↦ b.coord (a i) w‖) := by
  let t := fun i ↦ b.coord (a i) w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  change ‖b.coord k w‖ ≤ (n : ℝ) * (C * ‖t‖)
  rw [coord_eq_sum_exchanges b ha hw k]
  apply (norm_sum_le _ _).trans
  have hcard : (Finset.univ : Finset (Fin n)).card • (C * ‖t‖) = (n : ℝ) * (C * ‖t‖) := by
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ ?_) hcard.le
  intro i _
  rw [norm_mul]
  exact mul_le_mul (hc i k) (norm_le_pi_norm t i) (norm_nonneg _) hC

/-- One-sided stability. Only the vector being tested needs a nearby vector
in the centre space. In particular there is no continuity hypothesis on a
choice of frames for the perturbed subspaces. -/
theorem norm_le_pivot_of_close {a : Fin n → Fin m} {x y : Fin m → ℂ}
    (hy : ‖y‖ ≤ (n : ℝ) * ‖y ∘ a‖)
    (hxy : 2 * ((n : ℝ) + 1) * ‖x - y‖ ≤ ‖x‖) :
    ‖x‖ ≤ 2 * (n : ℝ) * ‖x ∘ a‖ := by
  have hd : ‖x ∘ a - y ∘ a‖ ≤ ‖x - y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm (x - y) (a i)
  have hp := (norm_le_norm_add_norm_sub (x ∘ a) (y ∘ a)).trans
    (add_le_add le_rfl hd)
  have ht := hy.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
  linarith only [hxy,ht,norm_le_norm_add_norm_sub' x y]

/-- A fixed, possibly redundant, injective family of observations supplies
exactly the rank many distinct rows. The relative tolerance depends only on
the rank. No limit of subspaces, block invariance, or choice of a local basis
for the perturbation is an input. -/
theorem exists_stable_pivot (R : V →ₗ[ℂ] (Fin m → ℂ)) (hR : Function.Injective R)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    ∃ a : Fin (finrank ℂ U) → Fin m, Function.Injective a ∧
      (∀ y ∈ U, ‖R y‖ ≤ (finrank ℂ U : ℝ) * ‖R y ∘ a‖) ∧
      ∀ x : V, (∃ y ∈ U, 2 * ((finrank ℂ U : ℝ) + 1) * ‖R x - R y‖ ≤ ‖R x‖) →
        ‖R x‖ ≤ 2 * (finrank ℂ U : ℝ) * ‖R x ∘ a‖ := by
  let f := R.comp U.subtype
  let e := finBasis ℂ U
  let b := Pi.basisFun ℂ (Fin m)
  have hf : Function.Injective f := hR.comp U.subtype_injective
  obtain ⟨a,hi,ha,hc⟩ := exists_maximal_minor b (e.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hf))
  have h (y : V) (hy : y ∈ U) : ‖R y‖ ≤ (finrank ℂ U : ℝ) * ‖R y ∘ a‖ := by
    have hw : R y ∈ Submodule.span ℂ (Set.range (f ∘ e)) := by
      rw [Set.range_comp,← Submodule.map_span,e.span_eq]
      exact ⟨⟨y,hy⟩,Submodule.mem_top,rfl⟩
    have hbound := norm_le_pivot_of_exchanges b ha zero_le_one (fun i k ↦ hc _) hw
    simpa only [b,Pi.basisFun_equivFun,LinearEquiv.refl_apply,Basis.coord_apply,
      Pi.basisFun_repr,one_mul,Function.comp_def] using hbound
  refine ⟨a,hi,h,?_⟩
  rintro x ⟨y,hy,hxy⟩
  exact norm_le_pivot_of_close (h y hy) hxy

variable [FiniteDimensional ℂ V]

/-- A single constant controls every subspace and every rank. Selections
are from a fixed finite menu of rows; neither the rows in the menu nor the
constant depend on the centre. The selected indices may depend on it. -/
theorem exists_uniform_row_menu {ι : Type} [Fintype ι] (row : ι → V →ₗ[ℂ] ℂ)
    (hrow : ∀ x : V, (∀ i, row i x = 0) → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Submodule ℂ V, ∃ a : Fin (finrank ℂ U) → ι,
      Function.Injective a ∧ ∀ x : V,
        ‖fun i ↦ row (a i) x‖ ≤ C * ‖x‖ ∧
        ((∃ y ∈ U, C * ‖x - y‖ ≤ ‖x‖) → ‖x‖ ≤ C * ‖fun i ↦ row (a i) x‖) := by
  let e := (Fintype.equivFin ι).symm
  let R : V →ₗ[ℂ] (Fin (Fintype.card ι) → ℂ) := LinearMap.pi (fun i ↦ row (e i))
  have hR : R.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hrow x
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hx j
  obtain ⟨S,hS⟩ := R.exists_leftInverse_of_injective hR
  let M := ‖R.toContinuousLinearMap‖
  let N := ‖S.toContinuousLinearMap‖ + 1
  let d : ℝ := finrank ℂ V
  let C := max (M + 1) (max (N * (2 * d)) (N * (2 * (d + 1) * M)))
  have hm : 0 ≤ M := norm_nonneg _
  have hn : 0 < N := by unfold N; positivity
  have hc : M + 1 ≤ C := le_max_left _ _
  have hC : max (N * (2 * d)) (N * (2 * (d + 1) * M)) ≤ C := le_max_right _ _
  have hupper (x : V) : ‖R x‖ ≤ M * ‖x‖ := R.toContinuousLinearMap.le_opNorm x
  have hlower (x : V) : ‖x‖ ≤ N * ‖R x‖ := by
    have he : S (R x) = x := DFunLike.congr_fun hS x
    calc
      ‖x‖ = ‖S (R x)‖ := congrArg norm he.symm
      _ ≤ ‖S.toContinuousLinearMap‖ * ‖R x‖ := S.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖R x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)
  refine ⟨C,(add_pos_of_nonneg_of_pos hm one_pos).trans_le hc,fun U ↦ ?_⟩
  have hd : (finrank ℂ U : ℝ) ≤ d := by unfold d; exact_mod_cast U.finrank_le
  obtain ⟨a,ha,_,h⟩ := exists_stable_pivot R (LinearMap.ker_eq_bot.mp hR) U
  refine ⟨e ∘ a,e.injective.comp ha,fun x ↦ ?_⟩
  change ‖R x ∘ a‖ ≤ C * ‖x‖ ∧ (_ → ‖x‖ ≤ C * ‖R x ∘ a‖)
  constructor
  · have he : ‖R x ∘ a‖ ≤ ‖R x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i ↦ norm_le_pi_norm _ (a i))
    exact he.trans ((hupper x).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans hc) (norm_nonneg _)))
  rintro ⟨y,hy,hxy⟩
  have hsmall : 2 * ((finrank ℂ U : ℝ) + 1) * ‖R x - R y‖ ≤ ‖R x‖ := by
    rw [← map_sub]
    apply le_trans (b := 2 * (d + 1) * (M * ‖x - y‖))
    · exact mul_le_mul (by gcongr) (hupper _) (norm_nonneg _) (by unfold d; positivity)
    apply le_of_mul_le_mul_left _ hn
    rw [← mul_assoc (2 * (d + 1)),← mul_assoc N]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
      (norm_nonneg _)).trans (hxy.trans (hlower x))
  apply (hlower x).trans
  apply (mul_le_mul_of_nonneg_left (h x ⟨y,hy,hsmall⟩) hn.le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) hn.le).trans
    ((le_max_left _ _).trans hC)

/-- Quantitative single-block selection, without requiring the subspace to
split into blocks. The same rows work on every family within the specified
one-sided gap of this centre. They need not work on a whole punctured disc. -/
theorem exists_stable_block_readout {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)] (π : ∀ j, V →ₗ[ℂ] W j)
    (hπ : ∀ x : V, (∀ j, π j x = 0) → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Submodule ℂ V,
      ∃ (ψ : Fin (finrank ℂ U) → ι) (ℓ : ∀ i, W (ψ i) →ₗ[ℂ] ℂ),
        ∀ x : V, ‖fun i ↦ ℓ i (π (ψ i) x)‖ ≤ C * ‖x‖ ∧
          ((∃ y ∈ U, C * ‖x - y‖ ≤ ‖x‖) → ‖x‖ ≤ C * ‖fun i ↦ ℓ i (π (ψ i) x)‖) := by
  let b := fun j ↦ finBasis ℂ (W j)
  let row : (Σ j, Fin (finrank ℂ (W j))) → V →ₗ[ℂ] ℂ := fun k ↦
    ((b k.1).coord k.2).comp (π k.1)
  have hrow (x : V) (h : ∀ k, row k x = 0) : x = 0 := by
    apply hπ x
    intro j
    apply (b j).repr.injective
    rw [map_zero]
    ext i
    exact h ⟨j,i⟩
  obtain ⟨C,hC,h⟩ := exists_uniform_row_menu row hrow
  refine ⟨C,hC,fun U ↦ ?_⟩
  obtain ⟨a,_,ha⟩ := h U
  exact ⟨fun i ↦ (a i).1,fun i ↦ (b (a i).1).coord (a i).2,ha⟩

namespace PeriodData
variable {X : Type} [TopologicalSpace X] [Plots X] {G : Type} [Group G]
    {M : Model V} [MulAction G (Flag M)] {B : Flag M}
    {period : X → Quotient (MulAction.orbitRel G (Flag M))} {x : X}

/-- One fixed maximizing pivot at each recorded step. Shrink once for both
the individual minors and the jump products, so the latter bound has no
exponent depending on the number of steps. -/
theorem exists_bounded_chart (D : PeriodData period x B) (b : Basis (Fin m) ℂ V)
    {C : ℝ} (hC : 1 < C) :
    ∃ (a : StepPivots B m) (U : Set X), IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      (∀ p, Function.Injective (a p) ∧ ∀ k,
        ‖minor b (D.frame x p.val) k / minor b (D.frame x p.val) (a p)‖ ≤ 1) ∧
      (∀ j, ‖D.coordinate b x j / D.coordinate b x (jumpPivots a)‖ ≤ 1) ∧
      ∀ y ∈ U,
        (∀ p, minor b (D.frame y p.val) (a p) ≠ 0 ∧ ∀ k,
          ‖minor b (D.frame y p.val) k / minor b (D.frame y p.val) (a p)‖ < C) ∧
        D.coordinate b y (jumpPivots a) ≠ 0 ∧
        ∀ j, ‖D.coordinate b y j / D.coordinate b y (jumpPivots a)‖ < C := by
  choose a hi hn hc using fun p : ↥M.steps ↦ exists_maximal_minor b (D.independent D.mem p.val)
  have hp : D.coordinate b x (jumpPivots a) ≠ 0 := by
    unfold coordinate graphCoordinate
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p _ ↦ hn (jumpStep p)
  have hprod (j : System.Index B m) : ‖D.coordinate b x j / D.coordinate b x (jumpPivots a)‖ ≤ 1 := by
    unfold coordinate graphCoordinate
    rw [← Finset.prod_div_distrib,norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_
    exact fun p _ ↦ hc (jumpStep p) (j p)
  have hstep : ∀ᶠ y in 𝓝 x, ∀ p : ↥M.steps, minor b (D.frame y p.val) (a p) ≠ 0 ∧
      ∀ k, ‖minor b (D.frame y p.val) k / minor b (D.frame y p.val) (a p)‖ < C := by
    apply eventually_all.mpr
    intro p
    have hm (k) : ContinuousAt (fun y ↦ minor b (D.frame y p.val) k) x :=
      ((hol_graph_minor (D.hood x D.mem) p.property b k).comp (D.hol x D.mem)).continuousAt
    refine ((hm (a p)).eventually_ne (hn p)).and (eventually_all.mpr fun k ↦ ?_)
    exact ((hm k).div (hm (a p)) (hn p)).norm.eventually_lt continuousAt_const
      ((hc p k).trans_lt hC)
  have htotal : ∀ᶠ y in 𝓝 x, D.coordinate b y (jumpPivots a) ≠ 0 ∧
      ∀ j, ‖D.coordinate b y j / D.coordinate b y (jumpPivots a)‖ < C := by
    have hm (j) := (D.hol_coordinate b D.mem j).continuousAt
    refine ((hm _).eventually_ne hp).and (eventually_all.mpr fun j ↦ ?_)
    exact ((hm j).div (hm _) hp).norm.eventually_lt continuousAt_const ((hprod j).trans_lt hC)
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp ((D.opened.eventually_mem D.mem).and
    (hstep.and htotal))
  exact ⟨a,U,ho,hx,fun _ hy ↦ (hs hy).1,fun p ↦ ⟨hi p,hc p⟩,hprod,fun _ hy ↦ (hs hy).2⟩

end PeriodData
end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- Quantitative local evaluation at every base point. There is no comparison
with any proposed sections: the minors are computed on bases of the actual
steps. The same pivot works for every spanning family, even one that varies
discontinuously. The bound on the jump product is `C`, not a power of `C`. -/
theorem exists_bounded_local_plucker (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V)
    {C : ℝ} (hC : 1 < C) :
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : StepPivots B m) (U : Set P.O.ratPt),
      ChartHorizontal D.W D.flag ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ D.W ∧
      F.PeriodTest U (stepValues b a ∘ D.flag) ∧
      (∀ k : StepIndex B m, ‖stepValues b a (D.flag x) k‖ ≤ 1) ∧
      (∀ j, ‖D.coordinate b x j / D.coordinate b x (jumpPivots a)‖ ≤ 1) ∧
      ∀ y ∈ U,
        (∀ p : ↥M.steps, Function.Injective (a p) ∧
          (∃ e : Basis (Fin (stepRank B p.val)) ℂ ((D.flag y).fil p.val),
            ∀ i, (e i : V) = stepFrame b B (D.flag y) p.val (a p) i) ∧
          ∀ w ∈ (D.flag y).fil p.val, ‖b.equivFun w‖ ≤
            (stepRank B p.val : ℝ) * (C * ‖fun i ↦ b.coord (a p i) w‖)) ∧
        (∀ k : StepIndex B m, ‖stepValues b a (D.flag y) k‖ < C ∧
          HolAt (fun z ↦ stepValues b a (D.flag z) k) y) ∧
        D.coordinate b y (jumpPivots a) ≠ 0 ∧
        (∀ j, ‖D.coordinate b y j / D.coordinate b y (jumpPivots a)‖ < C ∧
          HolAt (fun z ↦ D.coordinate b z j / D.coordinate b z (jumpPivots a)) y) ∧
        ∀ v : ∀ p : ↥(jumps B), Fin (stepRank B p.val) → V,
          (∀ p, Submodule.span ℂ (Set.range (v p)) = (D.flag y).fil p.val) →
          frameProduct b v (jumpPivots a) ≠ 0 ∧ ∀ j,
            frameProduct b v j / frameProduct b v (jumpPivots a) =
              D.coordinate b y j / D.coordinate b y (jumpPivots a) := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem (F.B.obj u))
  obtain ⟨a,U,ho,hx,hs,h0,hprod,hU⟩ := D.exists_bounded_chart b hC
  have ha (y) (hy : y ∈ U) (p) := ((hU y hy).1 p).1
  refine ⟨_,D,a,U,hh,ho,hx,hs,F.periodTest_of_step_incidence D b hs ha _ ?_,?_,hprod,?_⟩
  · exact fun y hy p ↦ stepValues_incident (D.hood y (hs hy)) (jumpStep p) (ha y hy _)
  · intro k
    rw [stepValues,stepFrame_eval (ha _ hx k.1)]
    exact (h0 k.1).2 k.2
  intro y hy
  have h := D.hood y (hs hy)
  obtain ⟨hc,hn,hj⟩ := hU y hy
  refine ⟨fun p ↦ ?_,fun k ↦ ?_,hn,fun j ↦ ⟨hj j,?_⟩,fun _ hv ↦ ?_⟩
  · obtain ⟨e,he,_⟩ := stepFrame_basis h (ha y hy p)
    refine ⟨(h0 p).1,⟨e,he⟩,fun w hw ↦ ?_⟩
    exact norm_le_pivot_of_exchanges b (ha y hy p) (zero_le_one.trans hC.le)
      (fun _ _ ↦ ((hc p).2 _).le) (by rw [D.spans (hs hy)]; exact hw)
  · constructor
    · rw [stepValues,stepFrame_eval (ha y hy k.1)]
      exact (hc k.1).2 k.2
    have hm (j) := (hol_graph_minor h k.1.property b j).comp (D.hol y (hs hy))
    apply ((hm k.2).div (hm (a k.1)) (ha y hy k.1)).congr
    filter_upwards [ho.eventually_mem hy] with z hz
    exact (stepFrame_eval (ha z hz k.1) k.2).symm
  · exact (D.hol_coordinate b (hs hy) j).div (D.hol_coordinate b (hs hy) _) hn
  · exact frameProduct_ratios_of_span h hv hn

end SelectedFrame

namespace Higgs.Plucker.Transverse

/-! ### Moving diagonal weights on one Plücker chart

Choose rows in the *product* of the marked blocks. This keeps the selection
constant uniform even if the embeddings of the blocks change from one centre
to another. Compare both vectors at the same weight, not by separately
comparing each one with a reference weight. Only one weight spread is lost.
The plane itself need not be a direct sum of block subspaces. -/

variable {ι Y V : Type} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n d : ℕ}

/-- Scalar weights on the observations, not on a presumed decomposition of
any filtration step. -/
def weightBlocks (w : ι → ℂ) (x : ι → Y) : ι → Y := fun j ↦ w j • x j

/-- A comparison at a single weight costs just the largest pairwise ratio.
In particular no common lower bound on the absolute weights is needed. -/
theorem norm_le_of_weightBlocks {w : ι → ℂ} (hw : ∀ j, w j ≠ 0) {x y : ι → Y}
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hs : ∀ j k, ‖w j‖ ≤ D * ‖w k‖)
    (h : ‖weightBlocks w x‖ ≤ K * ‖weightBlocks w y‖) : ‖x‖ ≤ K * D * ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * D * ‖y‖)).mpr
  intro k
  have hb : ‖weightBlocks w y‖ ≤ D * ‖w k‖ * ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D * ‖w k‖ * ‖y‖)).mpr
    intro j
    rw [weightBlocks,norm_smul]
    exact mul_le_mul (hs j k) (norm_le_pi_norm y j) (norm_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hw k))
  calc
    ‖w k‖ * ‖x k‖ = ‖weightBlocks w x k‖ := (norm_smul _ _).symm
    _ ≤ ‖weightBlocks w x‖ := norm_le_pi_norm _ k
    _ ≤ K * (D * ‖w k‖ * ‖y‖) := h.trans (mul_le_mul_of_nonneg_left hb hK)
    _ = _ := by ring

variable [FiniteDimensional ℂ Y]

/-- One unweighted rank-sized readout works simultaneously for every vector
and every nonzero system of block weights that brings it close to `U`.
The dimension and the centre of the plane may vary after fixing `C`. -/
theorem exists_weight_independent_readout (ι Y : Type) [Fintype ι]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (U : Submodule ℂ (ι → Y)), finrank ℂ U = d →
      ∀ (π : V →ₗ[ℂ] (ι → Y)) (M : ℝ), 0 < M →
      (∀ x, ‖π x‖ ≤ M * ‖x‖ ∧ ‖x‖ ≤ M * ‖π x‖) →
      ∃ L : V →ₗ[ℂ] (Fin d → ℂ), ∀ (w : ι → ℂ), (∀ j, w j ≠ 0) → ∀ x : V,
        (∃ u ∈ U, C * ‖weightBlocks w (π x) - u‖ ≤ ‖weightBlocks w (π x)‖) →
          (L x = 0 → x = 0) ∧ ∀ y, L x = L y → ∀ D : ℝ, 0 ≤ D →
            (∀ j k, ‖w j‖ ≤ D * ‖w k‖) → ‖x‖ ≤ C^2 * M^2 * D * ‖y‖ := by
  let p : ι → (ι → Y) →ₗ[ℂ] Y := fun j ↦ LinearMap.proj j
  obtain ⟨C,hC,h⟩ := exists_stable_block_readout (W := fun _ : ι ↦ Y) p
    (fun _ hx ↦ funext hx)
  refine ⟨C,hC,?_⟩
  rintro _ U rfl π M hM hπ
  obtain ⟨ψ,ℓ,hr⟩ := h U
  let L : V →ₗ[ℂ] (Fin (finrank ℂ U) → ℂ) := LinearMap.pi fun i ↦
    (ℓ i).comp ((p (ψ i)).comp π)
  refine ⟨L,fun w hw x hx ↦ ?_⟩
  have hc (y) (he : L x = L y) : ‖weightBlocks w (π x)‖ ≤ C^2 * ‖weightBlocks w (π y)‖ := by
    have eq : (fun i ↦ ℓ i (p (ψ i) (weightBlocks w (π x)))) =
        (fun i ↦ ℓ i (p (ψ i) (weightBlocks w (π y)))) := by
      funext i
      change ℓ i (w (ψ i) • π x (ψ i)) = ℓ i (w (ψ i) • π y (ψ i))
      rw [map_smul,map_smul]
      exact congrArg (fun t : ℂ ↦ w (ψ i) • t) (congrFun he i)
    have hb := (hr _).2 hx
    rw [eq] at hb
    rw [sq,mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (hr _).1 hC.le)
  constructor
  · intro he
    have hz : weightBlocks w (π x) = 0 := by
      have hb := hc 0 (he.trans (map_zero L).symm)
      have hzero : weightBlocks w (π 0) = 0 := by
        funext j
        simp [weightBlocks]
      rw [hzero,norm_zero,mul_zero] at hb
      exact norm_le_zero_iff.mp hb
    have hzero : π x = 0 := funext fun j ↦
      (smul_eq_zero.mp (show w j • π x j = 0 from congrFun hz j)).resolve_left (hw j)
    simpa [hzero] using (hπ x).2
  intro y he D hD hs
  have hu := norm_le_of_weightBlocks hw (sq_nonneg C) hD hs (hc y he)
  calc
    ‖x‖ ≤ M * ‖π x‖ := (hπ x).2
    _ ≤ M * (C^2 * D * (M * ‖y‖)) := mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (hπ y).1 (by positivity))) hM.le
    _ = _ := by ring

variable {A : Finset (Fin n)} {E : Cn n → Submodule ℂ V}

/-- Only weighted point-to-plane distances are tested. The plane and the
embedding `π` are fixed on one annulus, but can be chosen anew on the next.
Even the weights may depend on the individual vector. No bound on the spread
is required inside the annulus, and no projection or interpolant is an input. -/
def WeightedWindows (ι Y : Type) [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Finset (Fin n)) (E : Cn n → Submodule ℂ V) (d : ℕ) : Prop :=
  ∀ i ∈ A, ∀ C : ℝ, 0 < C → ∀ R : ℝ, 0 < R → ∀ K : ℝ, 0 < K →
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
      ∃ (q M : ℝ) (π : V →ₗ[ℂ] (ι → Y)) (U : Submodule ℂ (ι → Y)),
        8 ≤ q ∧ q * ‖y i‖ < R ∧ 0 < M ∧ finrank ℂ U = d ∧
        (∀ x, ‖π x‖ ≤ M * ‖x‖ ∧ ‖x‖ ≤ M * ‖π x‖) ∧
        ∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) → ∀ x ∈ E (Function.update y i z),
          ∃ w : ι → ℂ, (∀ j, w j ≠ 0) ∧
            (∃ u ∈ U, C * ‖weightBlocks w (π x) - u‖ ≤ ‖weightBlocks w (π x)‖) ∧
            (‖z‖ = ‖y i‖/q ∨ ‖z‖ = q*‖y i‖ →
              ∃ D : ℝ, 0 ≤ D ∧ (∀ j k, ‖w j‖ ≤ D * ‖w k‖) ∧ K * M^2 * D ≤ q)

/-- The ratios of weights enter only to the first power. In particular a
common scalar of arbitrarily large or small absolute value has no effect. -/
theorem WeightedWindows.readouts (h : WeightedWindows ι Y A E d) {i : Fin n} (hi : i ∈ A)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), (∀ j ∈ A, ‖y i‖ ≤ ‖y j‖) →
      ∃ (q : ℝ) (L : V →ₗ[ℂ] (Fin d → ℂ)), 8 ≤ q ∧ q * ‖y i‖ < R ∧
        ∀ z : ℂ, ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) → ∀ x ∈ E (Function.update y i z),
          (L x = 0 → x = 0) ∧ (‖z‖ = ‖y i‖/q ∨ ‖z‖ = q*‖y i‖ →
            ∀ v, L x = L v → ‖x‖ ≤ q * ε * ‖v‖) := by
  obtain ⟨C,hC,hr⟩ := exists_weight_independent_readout (V := V) ι Y
  filter_upwards [h i hi C hC R hR (C^2 / ε) (by positivity)] with y hy hm
  obtain ⟨q,M,π,U,hq,hqR,hM,hd,hπ,hw⟩ := hy hm
  obtain ⟨L,hL⟩ := hr d U hd π M hM hπ
  refine ⟨q,L,hq,hqR,fun z hz x hx ↦ ?_⟩
  obtain ⟨w,hn,hc,hb⟩ := hw z hz x hx
  refine ⟨(hL w hn x hc).1,fun he v hv ↦ ?_⟩
  obtain ⟨D,hD,hs,hcost⟩ := hb he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hε] at hcost
  exact ((hL w hn x hc).2 v hv D hD hs).trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))

/-- The plane dimension is forced on the punctured side as soon as there
are also `d` independent columns there. This upper bound needs no columns. -/
theorem WeightedWindows.eventually_finrank_le (h : WeightedWindows ι Y A E d)
    (hA : A.Nonempty) : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), finrank ℂ (E y) ≤ d := by
  filter_upwards [(eventually_all_finite A.finite_toSet).mpr fun i hi ↦
    h.readouts hi zero_lt_one zero_lt_one] with y hy
  obtain ⟨i,hi,hm⟩ := A.exists_min_image (fun j ↦ ‖y j‖) hA
  obtain ⟨q,L,hq,_,hr⟩ := hy i hi hm
  have hq' : 0 < q := by linarith only [hq]
  have hm' : ‖y i‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    refine ⟨(div_le_iff₀ hq').mpr ?_,?_⟩ <;>
      linarith only [norm_nonneg (y i),mul_le_mul_of_nonneg_right hq (norm_nonneg (y i))]
  have hi' := hr _ hm'
  rw [Function.update_eq_self] at hi'
  have hinj : Function.Injective (L.comp (E y).subtype) := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun v he ↦ Subtype.ext ((hi' v v.property).1 he)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

variable [FiniteDimensional ℂ V]
open Metric

/-- For interpolation, mere injectivity on the closed annulus is enough.
The norm of an inverse used to prove analyticity may vary without bound;
the resulting interpolant is independent of those inverses. -/
theorem exists_annular_interpolant_of_ker (y : Cn n) (i : Fin n) {r R : ℝ}
    (hy : ‖y i‖ ∈ Set.Icc r R) (L : V →ₗ[ℂ] (Fin d → ℂ))
    (hv : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → HasColumns E d (Function.update y i z))
    (hd : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → ∀ᶠ x in 𝓝 (Function.update y i z),
      finrank ℂ (E x) ≤ d)
    (hr : ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R → ∀ u ∈ E (Function.update y i z), L u = 0 → u = 0)
    {v : V} (he : v ∈ E y) :
    ∃ f : ℂ → V, f (y i) = v ∧ ∀ z : ℂ, ‖z‖ ∈ Set.Icc r R →
      AnalyticAt ℂ f z ∧ f z ∈ E (Function.update y i z) ∧ L (f z) = L v := by
  let ψ : ℂ → Cn n := Function.update y i
  let u := fun x ↦ Classical.epsilon fun w ↦ w ∈ E x ∧ L w = L v
  have hu (z : ℂ) (hz : ‖z‖ ∈ Set.Icc r R) :
      AnalyticAt ℂ u (ψ z) ∧ u (ψ z) ∈ E (ψ z) ∧ L (u (ψ z)) = L v := by
    let D := L.comp (E (ψ z)).subtype
    have hk : D.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx ↦
      Subtype.ext (hr z hz x x.property hx)
    obtain ⟨g,hg⟩ := D.exists_leftInverse_of_injective hk
    have hread : Angular.Reads L ‖g.toContinuousLinearMap‖ (E (ψ z)) := by
      intro x hx
      have hg' : g (L x) = (⟨x,hx⟩ : E (ψ z)) := DFunLike.congr_fun hg ⟨x,hx⟩
      have ht := g.toContinuousLinearMap.le_opNorm (L x)
      change ‖g (L x)‖ ≤ _ at ht
      rw [hg'] at ht
      exact ht
    exact Angular.reads_normalized hread (hv z hz) (hd z hz) (L v)
  refine ⟨u ∘ ψ,?_,fun z hz ↦ ?_⟩
  · have h := (hu _ hy).2
    have e : ψ (y i) = y := Function.update_eq_self _ _
    exact sub_eq_zero.mp (hr _ hy _ ((E (ψ (y i))).sub_mem h.1 (by rwa [e]))
      (by rw [map_sub,Function.comp_apply,h.2,sub_self]))
  · have ha : AnalyticAt ℂ ψ z := by
      apply analyticAt_pi_iff.mpr
      intro j
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hj]; exact analyticAt_const
    exact ⟨(hu _ hz).1.comp ha,(hu _ hz).2⟩

/-- An unweighted analytic interpolant on the original punctured base, with
no continuity assumption at all on the weights. Only its values on the two
edges require a quantitative estimate. -/
theorem WeightedWindows.annularLifts (h : WeightedWindows ι Y A E d)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y) : AnnularLifts A E := by
  intro i hi ε hε
  have hd := h.eventually_finrank_le ⟨i,hi⟩
  have hop : IsOpen (regularAxes A) := isOpen_ne_fun (by fun_prop) continuous_const
  have hn : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n),
      ∀ᶠ x in 𝓝 y, finrank ℂ (E x) ≤ d := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.mp hd).eventually_nhds] with y hy hh
    exact (hop.eventually_mem hy).mp hh
  obtain ⟨R,hR,hall⟩ := Metric.mem_nhdsWithin_iff.mp (hv.and hn)
  filter_upwards [h.readouts hi hR hε,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : Cn n) hR)] with y hy hyA hyR hm v hev
  obtain ⟨q,L,hq,hqR,hr⟩ := hy hm
  have hq' : 0 < q := by linarith only [hq]
  have ha := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mp hyA i hi)
  have hmid : ‖y i‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    refine ⟨(div_le_iff₀ hq').mpr ?_,?_⟩ <;>
      linarith only [ha,mul_le_mul_of_nonneg_right hq ha.le]
  have hs (z : ℂ) (hz : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖)) :
      Function.update y i z ∈ ball (0 : Cn n) R ∩ regularAxes A := by
    constructor
    · rw [mem_ball,dist_zero_right,pi_norm_lt_iff hR]
      intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact hz.2.trans_lt hqR
      rw [Function.update_of_ne hj]
      exact (norm_le_pi_norm y j).trans_lt (by simpa [mem_ball] using hyR)
    · apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases he : j = i
      · subst j; rw [Function.update_self]; exact norm_pos_iff.mp ((div_pos ha hq').trans_le hz.1)
      rw [Function.update_of_ne he]; exact Finset.prod_ne_zero_iff.mp hyA j hj
  obtain ⟨f,hf,hf'⟩ := exists_annular_interpolant_of_ker y i hmid L
    (fun z hz ↦ (hall (hs z hz)).1) (fun z hz ↦ (hall (hs z hz)).2)
    (fun z hz u hu ↦ (hr z hz u hu).1) hev
  refine ⟨q,f,hq,hf,fun z hz ↦ ⟨(hf' z hz).1,(hf' z hz).2.1⟩,?_⟩
  intro z hz
  have hz' : ‖z‖ ∈ Set.Icc (‖y i‖/q) (q*‖y i‖) := by
    rcases hz with hz|hz <;> rw [hz]
    · exact ⟨le_rfl,hmid.1.trans hmid.2⟩
    · exact ⟨hmid.1.trans hmid.2,le_rfl⟩
  exact (hr z hz' _ (hf' z hz').2.1).2 hz v (hf' z hz').2.2

/-- Both the exact cluster rank and the local Plücker evaluation on every
spanning basis. No marking is fixed across distinct annuli. -/
theorem WeightedWindows.plucker (h : WeightedWindows ι Y A E d) (hA : A.Nonempty)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), HasColumns E d y)
    {m : ℕ} (b : Basis (Fin m) ℂ V) :
    finrank ℂ (limitSpan (𝓝[regularAxes A] (0 : Cn n)) E) = d ∧
    ∃ (u : Cn n → Fin d → V) (a : Fin d → Fin m), AnalyticAt ℂ u 0 ∧
      Submodule.span ℂ (Set.range (u 0)) = limitSpan (𝓝[regularAxes A] (0 : Cn n)) E ∧
      minor b (u 0) a ≠ 0 ∧
      (∀ k, AnalyticAt ℂ (fun y ↦ minor b (u y) k / minor b (u y) a) 0) ∧
      ∀ᶠ y in 𝓝[regularAxes A] (0 : Cn n), Submodule.span ℂ (Set.range (u y)) = E y ∧
        ∀ v : Fin d → V, LinearIndependent ℂ v → (∀ i, v i ∈ E y) →
          minor b v a ≠ 0 ∧ ∀ k, minor b v k / minor b v a = minor b (u y) k / minor b (u y) a := by
  have hd := h.eventually_finrank_le hA
  have ho := (h.annularLifts hv).minimum
  exact ⟨finrank_limitSpan_of_minimum hv hd ho,exists_minimum_plucker b hv hd ho⟩

section PivotExtension

/-! ### The normalized Plücker germ through a crossing

Only incidence off the coordinate axes is tested. The value of the input
family on the axes is not used. The identities below hold as germs on the
*whole* polydisc, with one determinant factor for every choice of ambient
coordinates. They do not prescribe an algebraic line bundle. -/

variable {m l : ℕ} {x : Cn n} {b : Basis (Fin m) ℂ V} {a : Fin d → Fin m}
    {u v : Cn n → Fin d → V}

/-- An analytic basis normalized by actual ambient rows. No assertion about
its minors or compatibility with another choice is part of the definition. -/
structure PivotGerm (A : Finset (Fin n)) (E : Cn n → Submodule ℂ V) (x : Cn n)
    (b : Basis (Fin m) ℂ V) (a : Fin d → Fin m) (u : Cn n → Fin d → V) : Prop where
  analytic : AnalyticAt ℂ u x
  spans : ∀ᶠ y in 𝓝[regularAxes A] x, Submodule.span ℂ (Set.range (u y)) = E y
  rows : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ i j, b.coord (a j) (u y i) = if i = j then 1 else 0

private theorem axes_neBot (A : Finset (Fin n)) (x : Cn n) : (𝓝[regularAxes A] x).NeBot :=
  frequently_iff_neBot.mp (Deng.regular_product (s := A) (q := fun i (y : Cn n) ↦ y i)
    (fun i _ ↦ Deng.regular_coordinate x i)).2

private theorem axes_germ_eq {W : Type} [TopologicalSpace W] [T2Space W]
    {f g : Cn n → W} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (he : f =ᶠ[𝓝[regularAxes A] x] g) :
    f =ᶠ[𝓝 x] g := by
  filter_upwards [hf,hg,(eventually_nhdsWithin_iff.mp he).eventually_nhds] with y hy hy' h
  let : (𝓝[regularAxes A] y).NeBot := axes_neBot A y
  have hxy : f =ᶠ[𝓝[regularAxes A] y] g := eventually_nhdsWithin_iff.mpr h
  exact tendsto_nhds_unique_of_eventuallyEq
    (hy.tendsto.mono_left (nhdsWithin_le_nhds (s := regularAxes A)))
    (hy'.tendsto.mono_left (nhdsWithin_le_nhds (s := regularAxes A))) hxy

private theorem span_at_crossing (hi : LinearIndependent ℂ (u x))
    (hu : ∀ i, AnalyticAt ℂ (fun y ↦ u y i) x ∧ ∀ᶠ y in 𝓝[regularAxes A] x, u y i ∈ E y)
    (hd : finrank ℂ (limitSpan (𝓝[regularAxes A] x) E) ≤ d) :
    Submodule.span ℂ (Set.range (u x)) = limitSpan (𝓝[regularAxes A] x) E := by
  let := axes_neBot A x
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    intro U hU
    apply Eventually.frequently
    filter_upwards [(hu i).2,mem_nhdsWithin_of_mem_nhds
      ((hu i).1.continuousAt.preimage_mem_nhds hU)] with y he hy using ⟨u y i,hy,he⟩
  · rwa [finrank_span_eq_card hi,Fintype.card_fin]

namespace PivotGerm

/-- The imposed normalization extends, even though no value on a deleted
hyperplane was specified. -/
theorem normalized (h : PivotGerm A E x b a u) :
    ∀ᶠ y in 𝓝 x, ∀ i j, b.coord (a j) (u y i) = if i = j then 1 else 0 := by
  let := FiniteDimensional.complete ℂ V
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  have hc := ((b.coord (a j)).toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mp h.analytic i)
  exact axes_germ_eq (f := fun y ↦ b.coord (a j) (u y i))
    (g := fun _ ↦ if i = j then 1 else 0) (hc.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
    (Eventually.of_forall fun _ ↦ continuousAt_const) (h.rows.mono fun _ hy ↦ hy i j)

theorem minor_one (h : PivotGerm A E x b a u) : ∀ᶠ y in 𝓝 x, minor b (u y) a = 1 := by
  filter_upwards [h.normalized] with y hy
  unfold minor
  have hm : Matrix.of (fun i j ↦ b.coord (a j) (u y i)) = 1 := by
    ext i j; rw [Matrix.of_apply,hy,Matrix.one_apply]
  rw [hm,Matrix.det_one]

/-- In the fixed pivot chart every analytic vector incident only off the
axes has these analytic coefficients on the full neighbourhood. -/
theorem expand (h : PivotGerm A E x b a u) {w : Cn n → V} (hw : AnalyticAt ℂ w x)
    (he : ∀ᶠ y in 𝓝[regularAxes A] x, w y ∈ E y) :
    ∀ᶠ y in 𝓝 x, ∑ i, b.coord (a i) (w y) • u y i = w y := by
  let := FiniteDimensional.complete ℂ V
  have hs : AnalyticAt ℂ (fun y ↦ ∑ i, b.coord (a i) (w y) • u y i) x := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (((b.coord (a i)).toContinuousLinearMap.analyticAt _).comp hw).fun_smul
      (analyticAt_pi_iff.mp h.analytic i)
  refine axes_germ_eq (A := A) (f := fun y ↦ ∑ i, b.coord (a i) (w y) • u y i) (g := w)
    (hs.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
    (hw.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt) ?_
  filter_upwards [h.spans,h.rows,he] with y hu hn hy
  rw [← hu] at hy
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  have hcoef (i) : b.coord (a i) (w y) = c i := by
    rw [← hc,map_sum]; simp [map_smul,hn]
  simp only [hcoef,hc]

/-- A pivot fixes the basis as a germ, not just its projective class. -/
theorem unique (h : PivotGerm A E x b a u) (g : PivotGerm A E x b a v) : u =ᶠ[𝓝 x] v := by
  have he (j) := h.expand (analyticAt_pi_iff.mp g.analytic j) (g.spans.mono fun y hy ↦ by
    rw [← hy]; exact Submodule.subset_span (Set.mem_range_self j))
  filter_upwards [eventually_all.mpr he,g.normalized] with y hy hn
  funext j
  simpa [hn,ite_smul] using hy j

/-- Determinant multiplication for incident germs. One explicit factor
works for every ambient basis and every minor, including dependent rows. -/
theorem eval (h : PivotGerm A E x b a u) (hv : AnalyticAt ℂ v x)
    (he : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ i, v y i ∈ E y) :
    ∀ᶠ y in 𝓝 x, ∀ (c : Basis (Fin l) ℂ V) (k : Fin d → Fin l),
      minor c (v y) k = minor b (v y) a * minor c (u y) k := by
  have hr (i) := h.expand (analyticAt_pi_iff.mp hv i) (he.mono fun _ hy ↦ hy i)
  filter_upwards [eventually_all.mpr hr] with y hy c k
  unfold minor
  rw [← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply,← hy i,map_sum,Matrix.mul_apply]
  simp only [Matrix.of_apply,map_smul,smul_eq_mul]

/-- The comparison factor is an analytic unit precisely when the input
rows are independent at the centre. No off-axis nonvanishing suffices. -/
theorem unit_iff (h : PivotGerm A E x b a u) (hv : AnalyticAt ℂ v x)
    (he : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ i, v y i ∈ E y) :
    AnalyticAt ℂ (fun y ↦ minor b (v y) a) x ∧
      (minor b (v x) a ≠ 0 ↔ LinearIndependent ℂ (v x)) := by
  refine ⟨?_,independent_of_minor,fun hi ↦ ?_⟩
  · apply analyticAt_read_det (R := fun y ↦ Matrix.of fun i j ↦ b.coord (a j) (v y i))
    intro i j
    exact ((b.coord (a j)).toContinuousLinearMap.analyticAt _).comp (analyticAt_pi_iff.mp hv i)
  · obtain ⟨k,hk⟩ := exists_minor b hi
    rw [(h.eval (l := m) hv he).self_of_nhds b k] at hk
    exact (mul_ne_zero_iff.mp hk).1

/-- The transition unit is an actual minor, valid across all deleted axes.
The ambient bases used for normalization and evaluation may differ. -/
theorem change {q : ℕ} (h : PivotGerm A E x b a u) {c : Basis (Fin l) ℂ V} {j : Fin d → Fin l}
    (g : PivotGerm A E x c j v) :
    AnalyticAt ℂ (fun y ↦ minor b (v y) a) x ∧ minor b (v x) a ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ (e : Basis (Fin q) ℂ V) (k : Fin d → Fin q),
        minor e (v y) k = minor b (v y) a * minor e (u y) k := by
  have he : ∀ᶠ y in 𝓝[regularAxes A] x, ∀ i, v y i ∈ E y := by
    filter_upwards [g.spans] with y hy i
    rw [← hy]; exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨ha,hi⟩ := h.unit_iff g.analytic he
  exact ⟨ha,hi.mpr (independent_of_minor (g.minor_one.self_of_nhds.trans_ne one_ne_zero)),
    h.eval g.analytic he⟩

/-- On triple overlaps the units multiply, and reversed transitions are inverses. -/
theorem cocycle {q : ℕ} (h : PivotGerm A E x b a u) {c : Basis (Fin l) ℂ V} {j : Fin d → Fin l}
    {e : Basis (Fin q) ℂ V} {k : Fin d → Fin q}
    {w : Cn n → Fin d → V} (g : PivotGerm A E x c j v) (t : PivotGerm A E x e k w) :
    ∀ᶠ y in 𝓝 x, minor b (w y) a = minor c (w y) j * minor b (v y) a ∧
      minor b (v y) a * minor c (u y) j = 1 := by
  filter_upwards [(g.change (q := m) t).2.2,(h.change (q := l) g).2.2,g.minor_one] with y hy hy' hn
  exact ⟨hy b a,(hy' c j).symm.trans hn⟩

end PivotGerm

/-- The rank bound on cluster vectors selects a genuine ambient pivot and
a normalized analytic basis. The central plane is intrinsic; its pivot is
maximal among ordered minors. Neither an extended plane nor any values
of the original family along the divisor have to be supplied. -/
theorem exists_pivotGerm (b : Basis (Fin m) ℂ V)
    (hv : ∀ᶠ y in 𝓝[regularAxes A] x, HasColumns E d y)
    (hd : finrank ℂ (limitSpan (𝓝[regularAxes A] x) E) ≤ d) :
    ∃ (a : Fin d → Fin m) (u : Cn n → Fin d → V), Function.Injective a ∧
      PivotGerm A E x b a u ∧ Submodule.span ℂ (Set.range (u x)) = limitSpan (𝓝[regularAxes A] x) E ∧
      ∀ k, ‖minor b (u x) k‖ ≤ 1 := by
  obtain ⟨w,hw,he⟩ := germs_of_limitSpan hv hd
  have hspan := span_at_crossing hw he hd
  obtain ⟨a,hi,ha,hmax⟩ := exists_maximal_minor b hw
  let L : V →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun i ↦ b.coord (a i)
  have hL : ∀ z ∈ limitSpan (𝓝[regularAxes A] x) E, L z = 0 → z = 0 := by
    intro z hz hz'
    rw [← hspan] at hz
    have hrow (i) : b.coord (a i) z = 0 := congrFun hz' i
    apply b.ext_elem
    intro k
    rw [← Basis.coord_apply,coord_eq_sum_exchanges b ha hz]
    simp [hrow]
  obtain ⟨C,_,hc⟩ := uniform_inverse L hL
  obtain ⟨u,hu,hu0,_,hpu⟩ := germs_of_subpole L hv (ε := 0) (C := C)
    zero_lt_one (by simpa only [neg_zero,Real.rpow_zero,mul_one] using hc)
  have hg : PivotGerm A E x b a u := by
    refine ⟨hu,hpu.mono fun _ hy ↦ hy.2.2,?_⟩
    filter_upwards [hpu] with y hy i j
    change L (u y i) j = _
    simp only [hy.1 i,Pi.basisFun_apply,Pi.single_apply,eq_comm (a := j)]
  have hux := span_at_crossing hu0 (A := A) (E := E) (fun i ↦
    ⟨analyticAt_pi_iff.mp hu i,hg.spans.mono fun y hy ↦ by
      rw [← hy]; exact Submodule.subset_span (Set.mem_range_self i)⟩) hd
  refine ⟨a,u,hi,hg,hux,fun k ↦ ?_⟩
  obtain ⟨R,_,hr⟩ := minors_from_rows b (v := w x) (w := u x) (by
    rw [hux,← hspan]; exact fun i ↦ Submodule.subset_span (Set.mem_range_self i))
  have hk := hmax k
  rw [hr,hr,hg.minor_one.self_of_nhds,mul_one,mul_div_cancel_left₀ _
    (show R.det ≠ 0 by rw [hr,hg.minor_one.self_of_nhds,mul_one] at ha; exact ha)] at hk
  exact hk

end PivotExtension

end Higgs.Plucker.Transverse

namespace Higgs.Plucker

/-! ### A single normalized ambient frame for the entire flag

The bases used in `graphFrame` live in different filtration steps. The
operator below lifts all those steps at once. On the central grade of
index `p` it agrees with the graph of that step; on the entire step it
need not. Its compression back to each central step is unipotent, so that
this distinction does not change even the *unnormalized* Plücker minors.
-/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q : Flag M}

/-- One operator on the ambient space, using the splitting only at the centre. -/
def flagLift (B Q : Flag M) : Module.End ℂ V :=
  ∑ i ∈ M.steps, (B.graph Q i).toLinearMap.comp (B.Q i).toLinearMap

theorem flagLift_apply (B Q : Flag M) (v : V) :
    flagLift B Q v = ∑ i ∈ M.steps, B.graph Q i (B.Q i v) := by
  rw [flagLift, LinearMap.sum_apply]; rfl

theorem flagLift_self (B : Flag M) : flagLift B B = 1 := by
  ext v
  rw [flagLift_apply, Module.End.one_apply]
  refine Eq.trans ?_ (B.sum_Q v)
  exact Finset.sum_congr rfl fun i _ ↦ Flag.graph_eq B.mem_hood (B.Q_mem i v).1

theorem hol_flagLift (h : Q ∈ B.hood) (v : V) (l : Dual ℂ V) :
    HolAt (fun T ↦ l (flagLift B T v)) Q := by
  simp only [flagLift_apply, map_sum]
  apply RegAt.sum
  intro i hi
  let pr : (M.steps → Op V) →L[ℂ] Op V := ContinuousLinearMap.proj ⟨i,hi⟩
  let ev := ContinuousLinearMap.apply ℂ V (B.Q i v)
  exact flag_probe_hol (B,l.toContinuousLinearMap.comp (ev.comp pr)) h

theorem flagLift_grade (B Q : Flag M) {i : ℤ} (hi : i ∈ M.steps) {v : V}
    (hv : v ∈ B.grade i) : flagLift B Q v = B.graph Q i v := by
  rw [flagLift_apply, Finset.sum_eq_single_of_mem i hi]
  · rw [Q_on_grade B i hv, ite_eq_left rfl]
  · intro j _ hj
    rw [Q_on_grade B j hv, ite_eq_right hj, map_zero]

theorem flagLift_mem (B Q : Flag M) {p : ℤ} {v : V} (hv : v ∈ B.fil p) :
    flagLift B Q v ∈ Q.fil p := by
  rw [flagLift_apply]
  apply Submodule.sum_mem
  intro i _
  rcases le_or_gt p i with h|h
  · exact Q.pos.anti h (B.graph_mem Q i _)
  · rw [Flag.Q, sub_apply, B.P_eq (B.pos.anti h.le hv),
      B.P_eq (B.pos.anti (show i + 1 ≤ p by omega) hv), sub_self, map_zero]
    exact zero_mem _

private theorem project_after (B : Flag M) {i j : ℤ} (h : i ≤ j) (v : V) :
    B.P j (B.P i v) = B.P j v := by
  refine B.eq_of_h (B.P_mem ..) (B.P_mem ..) fun w hw ↦ ?_
  rw [B.h_P _ hw, B.h_P _ hw, B.h_P _ (B.pos.anti h hw)]

private theorem flagLift_lower (h : Q ∈ B.hood) (i : ℤ) (v : V)
    (hv : B.P (i+1) v = 0) : B.P i (flagLift B Q v) = B.P i v := by
  rw [flagLift_apply, map_sum]
  conv_rhs => rw [← B.sum_Q v, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_or_gt j i with hj|hj
  · rw [← project_after B hj (B.graph Q j _), Flag.P_graph h, project_after B hj]
  · have hz (k : ℤ) (hk : i + 1 ≤ k) : B.P k v = 0 := by
      rw [← project_after B hk, hv, map_zero]
    rw [Flag.Q, sub_apply, hz j (by omega), hz (j+1) (by omega), sub_self, map_zero]

private theorem nilpotent_of_lowers {W : Type} [AddCommGroup W] [Module ℂ W]
    (B : Flag M) (ι : W →ₗ[ℂ] V) (hi : Function.Injective ι) (f : Module.End ℂ W)
    (hl : ∀ (i : ℤ) (v : W), B.P (i+1) (ι v) = 0 → B.P i (ι (f v)) = 0) :
    IsNilpotent f := by
  have hz (k : ℕ) (i : ℤ) (v : W) (hk : M.hi < i + k) : B.P i (ι ((f ^ k) v)) = 0 := by
    induction k generalizing i with
    | zero =>
      rw [← B.sum_Q (ι ((f ^ 0) v)), map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hu := (Finset.mem_Icc.mp hj).2
      exact P_above_grade B (B.Q_mem j _) (by omega)
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hl _ _ (ih (i+1) (by omega))
  refine ⟨(M.hi + 1 - M.lo).toNat, ?_⟩
  ext v
  apply hi
  rw [LinearMap.zero_apply, map_zero]
  have hb (w : V) : B.P M.lo w = w := by
    apply B.P_eq
    rw [← B.sum_Q w]
    exact Submodule.sum_mem _ fun j hj ↦ B.pos.anti (Finset.mem_Icc.mp hj).1 (B.Q_mem j w).1
  simpa only [hb] using hz (M.hi + 1 - M.lo).toNat M.lo v (by omega)

private theorem det_of_lower {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {f : Module.End ℂ W} (hn : IsNilpotent (1 - f)) :
    LinearMap.det f = 1 := by
  obtain ⟨k,hk⟩ := hn
  have hc := (LinearMap.charpoly_eq_X_pow_iff (1 - f)).mpr
    (fun v ↦ ⟨k, by rw [hk, LinearMap.zero_apply]⟩)
  have he := LinearMap.eval_charpoly (1 - f) 1
  simpa only [hc, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one,
    sub_sub_cancel] using he.symm

/-- Strictly lowering in the *fixed* Hodge splitting, not monodromy. -/
theorem flagLift_nilpotent (h : Q ∈ B.hood) : IsNilpotent (1 - flagLift B Q) := by
  apply nilpotent_of_lowers B LinearMap.id Function.injective_id
  intro i v hv
  change B.P i (v - flagLift B Q v) = 0
  rw [map_sub, flagLift_lower h i v hv, sub_self]

theorem flagLift_det (h : Q ∈ B.hood) : LinearMap.det (flagLift B Q) = 1 :=
  det_of_lower (flagLift_nilpotent h)

/-- The normalized change of ambient frame. No basis of the moving space is chosen. -/
def flagLiftEquiv (h : Q ∈ B.hood) : V ≃ₗ[ℂ] V := by
  have hi : Function.Injective (flagLift B Q) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    exact one_ne_zero ((flagLift_det h).symm.trans
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  exact LinearEquiv.ofBijective (flagLift B Q) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem flagLift_map (h : Q ∈ B.hood) (p : ℤ) :
    (B.fil p).map (flagLift B Q) = Q.fil p := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,hv,rfl⟩
    exact flagLift_mem B Q hv
  · exact (stepRank_eq h p).le.trans ((flagLiftEquiv h).finrank_map_eq (B.fil p)).symm.le

theorem flagLift_carries (h : Q ∈ B.hood) : Carries (flagLiftEquiv h) B Q := by
  intro p v
  have he : (B.fil p).map (flagLiftEquiv h).toLinearMap = Q.fil p := flagLift_map h p
  rw [← he, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- Normalization on the graded pieces uniquely specifies the operator among
all maps that respect the two filtrations. Invertibility is not required. -/
theorem flagLift_unique (h : Q ∈ B.hood) {T : Module.End ℂ V}
    (hm : ∀ i ∈ M.steps, ∀ v ∈ B.grade i, T v ∈ Q.fil i)
    (hp : ∀ i ∈ M.steps, ∀ v ∈ B.grade i, B.P i (T v) = v) : T = flagLift B Q := by
  ext v
  rw [flagLift_apply]
  conv_lhs => rw [← B.sum_Q v, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv := B.Q_mem i v
  apply Flag.injOn_P (Flag.hood_close h i) (hm i hi _ hv) (B.graph_mem Q i _)
  rw [hp i hi _ hv, Flag.P_graph h, B.P_eq hv.1]

/-- Compress the common frame by graph projection back to a central step. -/
def flagCompression (B Q : Flag M) (p : ℤ) : Module.End ℂ (B.fil p) :=
  ((B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)).comp
    ((flagLift B Q).comp (B.fil p).subtype)

theorem flagCompression_nilpotent (h : Q ∈ B.hood) (p : ℤ) :
    IsNilpotent (1 - flagCompression B Q p) := by
  apply nilpotent_of_lowers B (B.fil p).subtype (B.fil p).subtype_injective
  intro i v hv
  change B.P (i+1) (v : V) = 0 at hv
  change B.P i ((v : V) - B.P p (flagLift B Q v)) = 0
  rcases le_or_gt p i with hi|hi
  · rw [map_sub, project_after B hi, flagLift_lower h i _ hv, sub_self]
  · rw [B.P_eq (B.pos.anti (show i+1 ≤ p by omega) v.property)] at hv
    rw [hv, map_zero, map_zero, sub_self, map_zero]

theorem flagCompression_det (h : Q ∈ B.hood) (p : ℤ) :
    LinearMap.det (flagCompression B Q p) = 1 := det_of_lower (flagCompression_nilpotent h p)

/-- Apply one and the same ambient operator to the fixed bases at all levels. -/
def liftedFrame (B Q : Flag M) (p : ℤ) (i : Fin (stepRank B p)) : V :=
  flagLift B Q (finBasis ℂ (B.fil p) i)

theorem liftedFrame_basis (h : Q ∈ B.hood) (p : ℤ) :
    ∃ e : Basis (Fin (stepRank B p)) ℂ (Q.fil p), ∀ i, (e i : V) = liftedFrame B Q p i := by
  let d := (flagLiftEquiv h).ofSubmodules (B.fil p) (Q.fil p) (flagLift_map h p)
  exact ⟨(finBasis ℂ (B.fil p)).map d, fun _ ↦ rfl⟩

/-- Exact equality, including at a zero minor, with no choice of a pivot,
scalar factor, nonzero denominator or extra comparison datum. -/
theorem liftedFrame_minor (h : Q ∈ B.hood) {m : ℕ} (b : Basis (Fin m) ℂ V)
    (p : ℤ) (a : Fin (stepRank B p) → Fin m) :
    minor b (liftedFrame B Q p) a = minor b (graphFrame B Q p) a := by
  let c := finBasis ℂ (B.fil p)
  let T := flagCompression B Q p
  let A := LinearMap.toMatrix c c T
  let L := (B.graph Q p).toLinearMap.comp (B.fil p).subtype
  have hv (i) : ∑ k, A k i • graphFrame B Q p k = liftedFrame B Q p i := by
    simp only [A, LinearMap.toMatrix_apply]
    change (∑ k, c.repr (T (c i)) k • L (c k)) = _
    simp only [← map_smul, ← map_sum, c.sum_repr]
    exact congrArg Subtype.val ((graphEquiv h p).apply_symm_apply
      ⟨_, flagLift_mem B Q (c i).property⟩)
  let H := Matrix.of fun i j ↦ b.coord (a j) (graphFrame B Q p i)
  have hm : (Matrix.of fun i j ↦ b.coord (a j) (liftedFrame B Q p i)) = A.transpose * H := by
    ext i j
    rw [Matrix.of_apply, ← hv, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
  unfold minor
  rw [hm, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, flagCompression_det h, one_mul]

/-- If the same polarization-preserving marking transports both the centres
and the moving flags, the normalized lifts intertwine. The two recorded
index windows may be different. -/
theorem flagLift_marked {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {N : Model W} {C R : Flag N} {e : V ≃ₗ[ℂ] W}
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (h₀ : Carries e B C) (he : Carries e Q R)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) :
    e.conj (flagLift B Q) = flagLift C R := by
  apply flagLift_unique hc
  · intro i _ v hv
    rw [LinearEquiv.conj_apply_apply, he]
    apply flagLift_mem
    rw [← h₀, e.apply_symm_apply]
    exact hv.1
  · intro i _ v hv
    have hz : B.P (i+1) (e.symm v) = 0 := by
      apply e.injective
      rw [← h₀.projection iso, e.apply_symm_apply, P_above_grade C hv (by omega), map_zero]
    rw [LinearEquiv.conj_apply_apply, h₀.projection iso, flagLift_lower hb _ _ hz,
      ← h₀.projection iso, e.apply_symm_apply, C.P_eq hv.1]

open Q478.Twelve.PolarizedDifferential in
/-- The first derivative of the one normalized lift at its centre is the
full lowering operator, not just its class modulo a filtration subspace. -/
theorem flagLift_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Flag M} {x : E} (hf : Horizontal (fun y ↦ (F y).fil) x) (u : E) (v : V) :
    fderiv ℂ (fun y ↦ flagLift (F x) (F y) v) x u = lowering F x u v := by
  let g := fun i y ↦ (F x).graph (F y) i ((F x).Q i v)
  have hg (i) (_ : i ∈ M.steps) : DifferentiableAt ℂ (g i) x :=
    (hf.section_graph (F x).mem_hood i ((F x).Q i v)).1.differentiableAt
  simp only [flagLift_apply]
  rw [fderiv_fun_sum hg, _root_.sum_apply]
  conv_rhs => rw [← (F x).sum_Q v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd := LinearMap.congr_fun (graph_derivative_block hf i u) ((F x).Q i v)
  change (fderiv ℂ (fun y ↦ (F x).graph (F y) i) x u) ((F x).Q i v) =
    lowering F x u ((F x).Q i ((F x).Q i v)) at hd
  rw [hf.fderiv_graph_apply (F x).mem_hood, Q_on_grade _ _ ((F x).Q_mem i v), ite_eq_left rfl] at hd
  exact hd

theorem liftedFrame_product (h : Q ∈ B.hood) {m : ℕ} (b : Basis (Fin m) ℂ V)
    (a : System.Index B m) :
    frameProduct b (fun p ↦ liftedFrame B Q p.val) a = graphCoordinate b B Q a :=
  Finset.prod_congr rfl fun p _ ↦ liftedFrame_minor h b p.val (a p)

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)

/-- From the selected period map alone, on a full chart around the requested
point, one holomorphically varying ambient operator transports the whole
filtration. Its moving bases give the actual homogeneous coordinates for
every ambient basis. This makes no assertion about algebraic sections. -/
theorem exists_common_plucker_frame (x : P.O.ratPt) :
    ∃ (B : Flag M) (D : PeriodData F.period x B),
      ChartHorizontal D.W D.flag ∧ flagLift B (D.flag x) = 1 ∧
      (∀ y ∈ D.W, LinearMap.det (flagLift B (D.flag y)) = 1 ∧
        (∀ v (l : Dual ℂ V), HolAt (fun z ↦ l (flagLift B (D.flag z) v)) y) ∧
        ∀ p, (B.fil p).map (flagLift B (D.flag y)) = (D.flag y).fil p ∧
          ∃ e : Basis (Fin (stepRank B p)) ℂ ((D.flag y).fil p),
            ∀ i, (e i : V) = flagLift B (D.flag y) (finBasis ℂ (B.fil p) i)) ∧
      ∀ {m : ℕ} (b : Basis (Fin m) ℂ V),
        let c := fun y ↦ frameProduct b (B := B) (fun p ↦ liftedFrame B (D.flag y) p.val)
        F.PeriodTest D.W c ∧ ∀ y ∈ D.W, c y = D.coordinate b y ∧
          (∃ a, c y a ≠ 0) ∧ ∀ a, HolAt (fun z ↦ c z a) y := by
  obtain ⟨u,rfl⟩ := F.B.onto x
  obtain ⟨D,hh,_⟩ := F.exists_horizontal_periodData_through (u := u) (F.mem (F.B.obj u))
  refine ⟨_,D,hh,by rw [D.center,flagLift_self],fun y hy ↦ ?_,fun {m} b ↦ ?_⟩
  · have h := D.hood _ hy
    exact ⟨flagLift_det h,fun v l ↦ (hol_flagLift h v l).comp (D.hol y hy),
      fun p ↦ ⟨flagLift_map h p,liftedFrame_basis h p⟩⟩
  · intro c
    have he (y) (hy : y ∈ D.W) : c y = D.coordinate b y :=
      funext fun a ↦ liftedFrame_product (D.hood _ hy) b a
    refine ⟨?_,fun y hy ↦ ⟨he y hy,by rw [he y hy]; exact D.exists_ne b hy,fun a ↦ ?_⟩⟩
    · intro A hs _ _ hp
      apply Set.Subsingleton.countable
      rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
      obtain ⟨d,hd,heq⟩ := hp _ hy _ hz
      rw [he y (hs hy),he z (hs hz)] at heq
      exact D.period_eq_of_projectively_equal (hs hy) (hs hz) hd heq
    · apply (D.hol_coordinate b hy a).congr
      filter_upwards [D.opened.eventually_mem hy] with z hz
      exact congrFun (he z hz).symm a

end SelectedFrame

namespace Higgs.Plucker
section ExchangePairing
variable {Z : Scheme.{0}} {n m : ℕ} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V} {B Q : Flag M}
    {a : System.Index B m} {b : Basis (Fin m) ℂ V}

/-- The relation of one extra column with the pivot columns, expressed in the
fixed ambient dual rather than in a choice of stalk basis. -/
def Block.pivotRelation (A : Block Z n m) (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    (u : Fin n → Fin m) (k : Fin m) : Dual ℂ V :=
  b.coord k - ∑ l, A.fiberCoord t u l k • b.coord (u l)

omit [FiniteDimensional ℂ V] in
/-- The proposed relation lies in the actual specialized kernel. -/
theorem Block.pivotRelation_mem (A : Block Z n m) (b : Basis (Fin m) ℂ V) (t : Z.pt ℂ)
    {u : Fin n → Fin m} (hu : t.eval (A.detSection u) ≠ 0) (k : Fin m) :
    A.pivotRelation b t u k ∈ (A.specialize b t).ker := by
  let := t.evalOs.toAlgebra
  obtain ⟨e,he,hc⟩ := A.fiberCoord_basis t hu
  rw [LinearMap.mem_ker, Block.pivotRelation, map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, Block.specialize_coord, hc, ← he, Basis.coord_apply]
  exact (e.sum_repr _).symm

/-- A single pairing measures exactly the defect between the actual flag
exchange and the specialized algebraic exchange. It need not vanish on the
rest of this filtration step, let alone on all steps. -/
theorem pairing_eq_exchange_sub (h : Q ∈ B.hood) (ha : graphCoordinate b B Q a ≠ 0)
    (s : Exchange a) (A : Block Z (stepRank B s.1.val) m) (t : Z.pt ℂ)
    (ht : t.eval (A.detSection (a s.1)) ≠ 0) :
    A.pivotRelation b t (a s.1) s.2.2.val (pivotFrame b a Q s.1 s.2.1) =
      graphCoordinate b B Q s.index / graphCoordinate b B Q a -
        t.eval (A.detSection (Function.update (a s.1) s.2.1 s.2.2.val)) /
          t.eval (A.detSection (a s.1)) := by
  obtain ⟨_,_,hδ⟩ := pivotFrame_basis h ha s.1
  rw [Block.pivotRelation, LinearMap.sub_apply, LinearMap.sum_apply, A.eval_exchange t ht]
  simp only [LinearMap.smul_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [pivotFrame, stepFrame, Basis.coord_equivFun_symm]
  exact congrArg (· - A.fiberCoord t (a s.1) s.2.1 s.2.2.val)
    (exchange_ratio (fun p ↦ minor b (graphFrame B Q p.val)) ha s).symm

end ExchangePairing
section ExchangeAxes
variable {n : ℕ} {z : Cn n} {g : Cn n → Cn n}

/-- A complex direction test involving only absolute increments.
On its own axis a coordinate must have a nonflat subsequence. On each
strictly earlier axis it need only have arbitrarily flat samples. Neither
values nor phases are prescribed and no later axis is tested. -/
def TriangularSamples (g : Cn n → Cn n) (z : Cn n) : Prop :=
  (∀ i, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ t in 𝓝[≠] (0 : ℂ),
      δ ≤ ‖t⁻¹ * (g (z + t • Pi.single i 1) i - g z i)‖) ∧
  ∀ i j, j < i → ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[≠] (0 : ℂ),
      ‖t⁻¹ * (g (z + t • Pi.single j 1) i - g z i)‖ ≤ ε

private theorem exchange_slope (hg : DifferentiableAt ℂ g z) (i j : Fin n) :
    Tendsto (fun t : ℂ ↦ ‖t⁻¹ * (g (z + t • Pi.single j 1) i - g z i)‖)
      (𝓝[≠] 0) (𝓝 ‖(fderiv ℂ g z) (Pi.single j 1) i‖) := by
  let v : Cn n := Pi.single j 1
  let f := fun t : ℂ ↦ z + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z)
  have he : f 0 = z := by simp [f]
  have h := (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf he.symm).tendsto_slope_zero
  have hi := (tendsto_pi_nhds.mp h i).norm
  simpa only [Function.comp_apply, zero_add, he, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using hi

/-- The selected derivative is upper triangular with nonzero diagonal,
although the samples on different axes need not have a common scale. -/
theorem TriangularSamples.surjective (ht : TriangularSamples g z)
    (hg : DifferentiableAt ℂ g z) : Function.Surjective (fderiv ℂ g z) := by
  let A := LinearMap.toMatrix' (fderiv ℂ g z).toLinearMap
  have htri : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [show A i j = (fderiv ℂ g z) (Pi.single j 1) i from rfl]
    by_contra h
    obtain ⟨ε,hε,hlt⟩ := exists_between (norm_pos_iff.mpr h)
    exact (not_le.mpr hlt) (isClosed_Iic.mem_of_frequently_of_tendsto
      (ht.2 i j hij ε hε) (exchange_slope hg i j))
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    obtain ⟨δ,hδ,h⟩ := ht.1 i
    exact norm_pos_iff.mp (hδ.trans_le (isClosed_Ici.mem_of_frequently_of_tendsto h
      (exchange_slope hg i i)))
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨x, (LinearMap.toMatrix'_mulVec (fderiv ℂ g z).toLinearMap x).symm.trans hx⟩

/-- Along an axis, compare *increments* of the individual pairing error,
not its value at the centre. The sets of scales may all be disjoint. -/
def FlatLowerSamples (E : Cn n → Cn n) (z : Cn n) : Prop :=
  ∀ i j, j ≤ i → ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[≠] (0 : ℂ),
    ‖t⁻¹ * (E (z + t • Pi.single j 1) i - E z i)‖ ≤ ε

/-- A triangular family of arbitrarily flat defects suffices. Nothing is
assumed about the derivative of either function. -/
theorem TriangularSamples.of_flat_defect {E : Cn n → Cn n}
    (he : ∀ᶠ y in 𝓝 z, ∀ i, E y i = y i - g y i) (hf : FlatLowerSamples E z) :
    TriangularSamples g z := by
  have h (i j : Fin n) : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      t⁻¹ * (E (z + t • Pi.single j 1) i - E z i) =
        (if i = j then 1 else 0) - t⁻¹ * (g (z + t • Pi.single j 1) i - g z i) := by
    have hc : Tendsto (fun t : ℂ ↦ z + t • (Pi.single j 1 : Cn n)) (𝓝[≠] 0) (𝓝 z) := by
      have ht : Continuous (fun t : ℂ ↦ z + t • (Pi.single j 1 : Cn n)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using
        (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    filter_upwards [hc.eventually he, self_mem_nhdsWithin] with t ht hn
    have ht0 : t ≠ 0 := hn
    rw [ht i, he.self_of_nhds i, sub_sub_sub_comm, mul_sub]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, add_sub_cancel_left,
      ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  constructor
  · intro i
    refine ⟨1/2, by norm_num, ((hf i i le_rfl (1/2) (by norm_num)).and_eventually (h i i)).mono ?_⟩
    rintro t ⟨ht,heq⟩
    rw [heq, ite_eq_left rfl] at ht
    have hle := (norm_sub_norm_le _ _).trans ht
    rw [norm_one] at hle
    linarith
  · intro i j hji ε hε
    apply ((hf i j hji.le ε hε).and_eventually (h i j)).mono
    rintro t ⟨ht,heq⟩
    rwa [heq, ite_eq_right (ne_of_gt hji), zero_sub, norm_neg] at ht

end ExchangeAxes

/-- Rank test for regular sections already supplied on an integral projective
model. The samples can come from separate punctured sequences for each pair. -/
theorem big_of_triangular_samples {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    {n : ℕ} (hn : n = dim T.X) (K : T.X.Line) {d : ℕ} (hd : 0 < d)
    {s : T.X.Raw} (hs : (K ^ d).Reg s) {t : Fin n → T.X.Raw}
    (ht : ∀ i, (K ^ d).Reg (t i)) {u : Cn n → T.ratPt} {z : Cn n} (hu : HolAt u z)
    (hz : (u z).val.eval s ≠ 0)
    (h : TriangularSamples (fun y i ↦ (u y).val.eval (t i) / (u y).val.eval s) z) :
    Big K := by
  subst n
  have := IsProjective.isProper T.π
  have hu' : HolAt (fun y ↦ (u y).val) z := regAt_subtype_val.comp hu
  have ha : AnalyticAt ℂ (fun y i ↦ (u y).val.eval (t i) / (u y).val.eval s) z :=
    analyticAt_pi_iff.mpr fun i ↦ analyticAt_eval_ratio hs (ht i) hu' hz
  refine big_from_chart T.π K d hd s hs t ht (fun y ↦ (u y).val) z ?_ ha
    (h.surjective ha.differentiableAt)
  filter_upwards [eventually_eval_ne hs hu'.continuousAt hz] with y hy
  exact ⟨(u y).property,hy⟩

section SelectedProducts
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {m n : ℕ} {a : System.Index B m} (s : Fin n → Exchange a)

/-- Repeated exchanges of a single step cost only one determinant line. -/
def exchangeJumps : Finset ↥(jumps B) := Finset.univ.image fun i ↦ (s i).1

/-- The selected jump attached to the given coordinate. -/
def exchangeSlot (i : Fin n) : ↥(exchangeJumps s) :=
  ⟨(s i).1, Finset.mem_image_of_mem (fun l ↦ (s l).1) (Finset.mem_univ i)⟩

omit [FiniteDimensional ℂ V] in
theorem exchangeJumps_card : (exchangeJumps s).card ≤ n :=
  Finset.card_image_le.trans (by simp)

variable {Z : Scheme.{0}} (A : ∀ p : ↥(exchangeJumps s), Block Z (stepRank B p.val.val) m)

/-- Only the supplied blocks contribute to the product. -/
def exchangeProduct (k : System.Index B m) : Z.Raw :=
  ∏ p, (A p).detSection (k p.val)

omit [FiniteDimensional ℂ V] in
theorem exchangeProduct_reg (k : System.Index B m) :
    (∏ p, (A p).line).Reg (exchangeProduct s A k) :=
  LineBundle.reg_prod (N := fun p ↦ (A p).line) (f := fun p ↦ (A p).detSection (k p.val))
    fun p _ ↦ (A p).reg _

/-- One scalar on one vector per selected exchange. -/
def exchangePairing (b : Basis (Fin m) ℂ V) (Q : Flag M) (t : Z.pt ℂ) : Cn n :=
  fun i ↦ (A (exchangeSlot s i)).pivotRelation b t (a (s i).1) (s i).2.2.val
    (pivotFrame b a Q (s i).1 (s i).2.1)

/-- The omitted factors cancel without any evaluation assumption at the
omitted steps. Only the denominator of the smaller product is needed. -/
theorem exchangePairing_eq {b : Basis (Fin m) ℂ V} {Q : Flag M} (h : Q ∈ B.hood)
    (ha : graphCoordinate b B Q a ≠ 0) (t : Z.pt ℂ)
    (ht : t.eval (exchangeProduct s A a) ≠ 0) (i : Fin n) :
    exchangePairing s A b Q t i =
      graphCoordinate b B Q (s i).index / graphCoordinate b B Q a -
        t.eval (exchangeProduct s A (s i).index) / t.eval (exchangeProduct s A a) := by
  simp only [exchangeProduct, map_prod] at ht ⊢
  have hp := Finset.prod_ne_zero_iff.mp ht
  rw [exchangePairing, pairing_eq_exchange_sub h ha (s i) (A (exchangeSlot s i)) t
    (hp (exchangeSlot s i) (Finset.mem_univ _)), ← Finset.prod_div_distrib,
    Finset.prod_eq_single_of_mem (exchangeSlot s i) (Finset.mem_univ _)]
  · simp only [exchangeSlot, Exchange.index, Function.update_self]
  · intro p hmem hp'
    have hne : p.val ≠ (s i).1 := fun e ↦ hp' (Subtype.ext e)
    rw [Exchange.index, Function.update_of_ne hne, div_self (hp p hmem)]

end SelectedProducts
section SparsePositivity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {m n : ℕ} {a : System.Index B m} (s : Fin n → Exchange a)
    {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (A : ∀ p : ↥(exchangeJumps s), Block T.X (stepRank B p.val.val) m)

/-- Given algebraic blocks on just the selected jumps, a single pivot test
per block at the centre and scalar pairing samples suffice. There is no
comparison on an open set and no hypothesis on arbitrary column relations. -/
theorem big_of_exchangePairing_samples (hn : n = dim T.X) (b : Basis (Fin m) ℂ V)
    {u : Cn n → T.ratPt} {z : Cn n} {q : Cn n → Flag M} (hu : HolAt u z)
    (hq : ∀ᶠ y in 𝓝 z, q y ∈ B.hood ∧ graphCoordinate b B (q y) a ≠ 0 ∧
      ∀ i, graphCoordinate b B (q y) (s i).index / graphCoordinate b B (q y) a = y i)
    (hp : ∀ p, (u z).val.eval ((A p).detSection (a p.val)) ≠ 0)
    (hf : FlatLowerSamples (fun y ↦ exchangePairing s A b (q y) (u y).val) z) :
    Big (∏ p, (A p).line) := by
  have hz : (u z).val.eval (exchangeProduct s A a) ≠ 0 := by
    rw [exchangeProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ hp p
  have hu' : HolAt (fun y ↦ (u y).val) z := regAt_subtype_val.comp hu
  have hd := eventually_eval_ne (exchangeProduct_reg s A a) hu'.continuousAt hz
  refine big_of_triangular_samples hn (∏ p, (A p).line) Nat.one_pos (s := exchangeProduct s A a)
    (by rw [pow_one]; exact exchangeProduct_reg s A a)
    (t := fun i ↦ exchangeProduct s A (s i).index)
    (fun i ↦ by rw [pow_one]; exact exchangeProduct_reg s A _) hu hz
    (TriangularSamples.of_flat_defect ?_ hf)
  filter_upwards [hq,hd] with y hy hdy
  intro i
  rw [exchangePairing_eq s A hy.1 hy.2.1 _ hdy, hy.2.2 i]

end SparsePositivity
end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
attribute [local instance] FinitePatch.sm FinitePatch.irr

/-- A fixed list of proper exchanges actually gives analytic coordinates on
open sets arbitrarily close to the requested point. The chart is made out
of the minors of the common ambient lift, and its inverse has exactly the
specified exchange ratios. No algebraic model or evaluation data occur. -/
theorem exists_plucker_exchange_charts (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B m) (s : Fin n → Exchange a),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x a ≠ 0 ∧
      ∀ U ∈ 𝓝 x, ∃ c : Analytic.Chart P.O.ratPt (Cn n),
        c.source.Nonempty ∧ c.source ⊆ U ∩ D.W ∧
        (∀ y ∈ c.source, D.coordinate b y a ≠ 0) ∧
        (∀ y ∈ c.source, ∀ i, c y i = D.coordinate b y (s i).index / D.coordinate b y a) ∧
        ∀ z ∈ c.target,
          let C := frameProduct b (B := B) (fun p ↦ liftedFrame B (D.flag (c.symm z)) p.val)
          C a ≠ 0 ∧ (∀ i, C (s i).index / C a = z i) ∧
            invisible (fun w ↦ (D.flag (c.symm w)).fil) z = ⊥ := by
  obtain ⟨B,D,a,e,s,hh,hx,ha,hf⟩ := F.exists_fixed_immersive_exchange x b
  let r := fun y i ↦ D.coordinate b y (s i).index / D.coordinate b y a
  refine ⟨B,D,a,s,hh,ha,?_⟩
  intro U hU
  have he : e.symm (e x) = x := e.left_inv hx
  have hu : ∀ᶠ w in 𝓝 (e x), e.symm w ∈ interior U :=
    (e.symm_regAt (e.map_source hx)).continuousAt.eventually
      (isOpen_interior.eventually_mem (by
        change e.symm (e x) ∈ interior U
        rw [he]
        exact mem_interior_iff_mem_nhds.mpr hU))
  obtain ⟨w,⟨hw,hd,hn,_,hg,hs⟩,hwU⟩ := (hf.and_eventually hu).exists
  have hi : HolIsoAt (r ∘ e.symm) w := HolIsoAt.of_fderiv_bijective (holAt_of_analyticAt hg)
    ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℂ (r ∘ e.symm) w).toLinearMap)).mpr hs,hs⟩
  have hr : HolIsoAt r (e.symm w) := (e.symm.holIsoAt hw).comp_iff.mp hi
  have hN : ∀ᶠ y in 𝓝 (e.symm w), y ∈ U ∩ D.W ∧ D.coordinate b y a ≠ 0 :=
    Eventually.and (inter_mem (mem_interior_iff_mem_nhds.mp hwU) (D.opened.mem_nhds hd))
      ((D.hol_coordinate b hd a).continuousAt.eventually_ne hn)
  obtain ⟨c,hc,hcr,hsub⟩ := hr.exists_chart_subset hN
  refine ⟨c,⟨_,hc⟩,fun _ hy ↦ (hsub hy).1,fun _ hy ↦ (hsub hy).2,?_,?_⟩
  · intro y _ i
    exact congrFun (congrFun hcr y) i
  intro z hz
  have hy := hsub (c.map_target hz)
  have hD := hy.1.2
  have hid : r ∘ c.symm =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.eventually_mem hz] with t ht
    exact (congrFun hcr (c.symm t)).symm.trans (c.right_inv ht)
  have hsur : Function.Surjective (fderiv ℂ (r ∘ c.symm) z) := by
    rw [hid.fderiv_eq, fderiv_id]
    exact Function.surjective_id
  have hq : HolAt (D.flag ∘ c.symm) z := (D.hol _ hD).comp (c.symm_regAt hz)
  have hcoord : frameProduct b (B := B) (fun p ↦ liftedFrame B (D.flag (c.symm z)) p.val) =
      D.coordinate b (c.symm z) := funext fun j ↦ liftedFrame_product (D.hood _ hD) b j
  dsimp only
  rw [hcoord]
  exact ⟨hy.2,fun i ↦ congrFun hid.eq_of_nhds i,
    invisible_eq_bot_of_exchange hq (D.hood _ hD) hy.2 s hsur⟩

/-- The choice of coordinates and of distinct jumps precedes every algebraic
input. On the chosen chart one may test at any single point with nonzero
pivots. Only lower triangular, scalar pairing samples are requested there.
This is conditional bigness of the supplied subproduct, not descent of the
analytic minors or existence of blocks on a compactification. -/
theorem exists_plucker_pairing_test (x : P.O.ratPt) {m : ℕ} (b : Basis (Fin m) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (a : System.Index B m) (s : Fin n → Exchange a),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x a ≠ 0 ∧ (exchangeJumps s).card ≤ n ∧
      (0 < n → (exchangeJumps s).Nonempty) ∧
      ∀ U ∈ 𝓝 x, ∃ c : Analytic.Chart P.O.ratPt (Cn n),
        c.source.Nonempty ∧ c.source ⊆ U ∩ D.W ∧
        (∀ y ∈ c.source, D.coordinate b y a ≠ 0 ∧
          ∀ i, c y i = D.coordinate b y (s i).index / D.coordinate b y a) ∧
        ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
          (j : P.O ⟶ T) [IsOpenImmersion j.hom]
          (A : ∀ p : ↥(exchangeJumps s), Block T.X (stepRank B p.val.val) m) (z : Cn n),
          z ∈ c.target →
          (∀ p, (j.pt (c.symm z)).val.eval ((A p).detSection (a p.val)) ≠ 0) →
          FlatLowerSamples (fun w ↦ exchangePairing s A b (D.flag (c.symm w))
            (j.pt (c.symm w)).val) z → Big (∏ p, (A p).line) := by
  obtain ⟨B,D,a,s,hh,ha,hs⟩ := F.exists_plucker_exchange_charts x b
  refine ⟨B,D,a,s,hh,ha,exchangeJumps_card s,fun hn ↦ ⟨_,(exchangeSlot s ⟨0,hn⟩).property⟩,?_⟩
  intro U hU
  obtain ⟨c,hc,hsub,hne,he,_⟩ := hs U hU
  refine ⟨c,hc,hsub,fun y hy ↦ ⟨hne y hy,he y hy⟩,?_⟩
  intro T _ _ _ j _ A z hz hp hf
  have hd : T.π.rdim (j.pt (c.symm z)).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (j.pt (c.symm z)).val.support]
    simp
  have hT := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (j.pt (c.symm z))
  rw [hd] at hT
  have hn : dim P.O.X = dim T.X := HasDim.unique
    (show HasDim (c.symm z) (dim P.O.X) from ⟨c,c.map_target hz⟩)
    ((j.holIsoAt_pt (c.symm z)).hasDim_iff.mpr hT)
  refine big_of_exchangePairing_samples s A hn b (u := j.pt ∘ c.symm) (q := D.flag ∘ c.symm)
    ((j.regAt_pt _).comp (c.symm_regAt hz)) ?_ hp hf
  filter_upwards [c.open_target.eventually_mem hz] with w hw
  have hy := c.map_target hw
  refine ⟨D.hood _ (hsub hy).2,hne _ hy,fun i ↦ ?_⟩
  exact (he _ hy i).symm.trans (congrFun (c.right_inv hw) i)

end SelectedFrame


namespace Higgs.Plucker.Block

/-! ### The kernel of a rectangular contraction in period coordinates

The rank of the algebraic block and the ranks of the flag steps need not
agree. Work throughout in the *fixed* vector space of column coefficients,
not in a moving trivialization of the logarithmic cotangent bundle. -/

variable {Z : Scheme.{0}} {r m d : ℕ} (A : Block Z r m) {a : Fin r → Fin m}
    {u : Cn d → Z.pt ℂ} {z : Cn d}

/-- Project to the actual kernel along the pivot columns. The formula also
makes sense at bad fibres; only the nonzero minor locus is used below. -/
def kernelProjection (a : Fin r → Fin m) (t : Z.pt ℂ) : Cn m →ₗ[ℂ] Cn m :=
  (Pi.basisFun ℂ (Fin m)).constr ℂ (fun k ↦ A.relation a k t)

theorem kernelProjection_apply (t : Z.pt ℂ) (v : Cn m) :
    A.kernelProjection a t v = ∑ k, v k • A.relation a k t := by
  simp [kernelProjection,Basis.constr_apply_fintype]

/-- This retraction onto the kernel is defined without a choice of basis
of the specialized sheaf. In particular it fixes arbitrary relations, not
just those coming from a single column. -/
theorem kernelProjection_fixed_iff (t : Z.pt ℂ) (ha : t.eval (A.detSection a) ≠ 0) (v : Cn m) :
    A.kernelProjection a t v = v ↔ v ∈ (A.columnMap t).ker := by
  constructor
  · intro hv
    rw [← hv, kernelProjection_apply]
    rw [← A.span_relation t ha]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))
  · intro hv
    let := t.evalOs.toAlgebra
    obtain ⟨e,he,hc⟩ := A.fiberCoord_basis t ha
    let b := Pi.basisFun ℂ (Fin m)
    let f := e.constr ℂ (b ∘ a)
    have h : A.kernelProjection a t = LinearMap.id - f.comp (A.columnMap t) := by
      apply b.ext
      intro k
      change (b.constr ℂ (fun j ↦ A.relation a j t)) (b k) = b k - f (A.columnMap t (b k))
      rw [Basis.constr_basis]
      simp only [relation, f, b, A.columnMap_basis, Basis.constr_apply_fintype,
        Function.comp_apply, hc, Basis.coord_apply, Basis.equivFun_apply]
    rw [h,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero,sub_zero]
    rfl

/-- A direction invisible to all *algebraic* one-column exchanges differentiates
an arbitrary projected vector into the central kernel. This uses the actual
ratios of regular determinants and does not assume a comparison of jets. -/
theorem kernelProjection_jet (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    {v : Cn d → Cn m} (hv : DifferentiableAt ℂ v z) :
    let p := fun y ↦ A.kernelProjection a (u y) (v y)
    DifferentiableAt ℂ p z ∧ ∀ ξ : Cn d, (∀ i k, fderiv ℂ (fun y ↦
      (u y).eval (A.detSection (Function.update a i k)) / (u y).eval (A.detSection a)) z ξ = 0) →
      fderiv ℂ p z ξ ∈ (A.columnMap (u z)).ker := by
  let c := fun k y ↦ v y k
  let R := fun k ↦ A.relation a k ∘ u
  have hc (k) : DifferentiableAt ℂ (c k) z := differentiableAt_pi.mp hv k
  have hR (k) : DifferentiableAt ℂ (R k) z := (A.relation_jet hu ha k).1.differentiableAt
  have hd (k) (_ : k ∈ Finset.univ) := (hc k).smul (hR k)
  dsimp only
  simp only [kernelProjection_apply]
  refine ⟨DifferentiableAt.fun_sum hd, fun ξ hξ ↦ ?_⟩
  change fderiv ℂ (fun y ↦ ∑ k, c k y • R k y) z ξ ∈ _
  rw [fderiv_fun_sum (A := fun k y ↦ c k y • R k y) hd, _root_.sum_apply, ← A.span_relation _ ha]
  apply Submodule.sum_mem
  intro k _
  have h0 : fderiv ℂ (R k) z ξ = 0 := (A.relation_jet hu ha k).2 ξ fun i ↦ hξ i k
  rw [fderiv_fun_smul (hc k) (hR k), add_apply, smul_apply, h0, smul_zero, zero_add,
    ContinuousLinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Agreement on a punctured sequence along a single direction suffices for
that direction only. The centre is recovered by continuity. -/
private theorem jet_eq_on_ray {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f g : Cn d → W} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (v : Cn d) (he : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f (z + t • v) = g (z + t • v)) :
    fderiv ℂ f z v = fderiv ℂ g z v := by
  let l := fun t : ℂ ↦ z + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z)
  have h0 : l 0 = z := by simp [l]
  have h₁ := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have h₂ := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hz : (f ∘ l) 0 = (g ∘ l) 0 := tendsto_nhds_unique_of_frequently_eq
    (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  apply tendsto_nhds_unique_of_frequently_eq h₁.tendsto_slope_zero h₂.tendsto_slope_zero
  exact he.mono fun t ht ↦ by simp only [zero_add,hz]; rw [show (f ∘ l) t = (g ∘ l) t from ht]

/-- If the varying vector belongs to the actual relation space just on
samples on the active axes of a direction, then its derivative along that
direction lies in the central kernel whenever the minors are stationary.
There is no regularity assumption on a moving kernel basis. -/
theorem ker_jet_of_ray_samples (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    {v : Cn d → Cn m} (hv : DifferentiableAt ℂ v z) (ξ : Cn d)
    (hξ : ∀ i k, fderiv ℂ (fun y ↦ (u y).eval (A.detSection (Function.update a i k)) /
      (u y).eval (A.detSection a)) z ξ = 0)
    (hs : ∀ j, ξ j ≠ 0 → ∃ᶠ t in 𝓝[≠] (0 : ℂ),
      let y := z + t • Pi.single j 1
      v y ∈ (A.columnMap (u y)).ker) :
    fderiv ℂ v z ξ ∈ (A.columnMap (u z)).ker := by
  let p := fun y ↦ A.kernelProjection a (u y) (v y)
  obtain ⟨hp,ht⟩ := A.kernelProjection_jet hu ha hv
  have he : fderiv ℂ v z ξ = fderiv ℂ p z ξ := by
    conv => lhs; rw [← (Pi.basisFun ℂ (Fin d)).sum_repr ξ, map_sum]
    conv => rhs; rw [← (Pi.basisFun ℂ (Fin d)).sum_repr ξ, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,Pi.basisFun_repr,Pi.basisFun_apply]
    by_cases hj : ξ j = 0
    · simp only [hj,zero_smul]
    congr 1
    apply jet_eq_on_ray hv hp
    let l := fun t : ℂ ↦ z + t • (Pi.single j 1 : Cn d)
    have hl : Tendsto l (𝓝[≠] 0) (𝓝 z) := by
      have hc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [l,zero_smul,add_zero] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    exact ((hs j hj).and_eventually (hl.eventually (eventually_eval_ne (A.reg a)
      hu.continuousAt ha))).mono fun t h ↦ ((A.kernelProjection_fixed_iff _ h.2 _).mpr h.1).symm
  rw [he]
  exact ht ξ hξ

section ExchangeReadouts
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {l : ℕ} {p : System.Index B l}
    {b : Basis (Fin l) ℂ V} {s : Fin d → Exchange p} {q : Cn d → Flag M}

/-- Sparse *value* comparisons between normalized rows and a rectangular block.
Each selected row may have its own affine map to the fixed coefficient space.
Only the linear part must detect one transverse coordinate at the centre.
Neither a row-space isomorphism nor a relation between the ranks is required. -/
def RowSamples (b : Basis (Fin l) ℂ V) (s : Fin d → Exchange p)
    (q : Cn d → Flag M) (u : Cn d → Z.pt ℂ) (z : Cn d) : Prop :=
  ∀ i, ∃ (L : V →L[ℂ] Cn m) (w : Cn m),
    (∀ v, (∀ k, b.coord (p (s i).1 k) v = 0) → L v ∈ (A.columnMap (u z)).ker →
      b.coord (s i).2.2.val v = 0) ∧
    ∀ j, j ≤ i → ∃ᶠ t in 𝓝[≠] (0 : ℂ),
      let y := z + t • Pi.single j 1
      w + L (pivotFrame b p (q y) (s i).1 (s i).2.1) ∈ (A.columnMap (u y)).ker

/-- All directions detected by the local coordinates are detected by the
algebraic exchanges. Take the last active coordinate of the direction:
only the corresponding row, and only its earlier axes and diagonal, are used. -/
theorem exchange_kernel_eq_zero (hu : HolAt u z) (ha : (u z).eval (A.detSection a) ≠ 0)
    (hq : HolAt q z) (h : q z ∈ B.hood) (hp : graphCoordinate b B (q z) p ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, ∀ i, graphCoordinate b B (q y) (s i).index / graphCoordinate b B (q y) p = y i)
    (hs : A.RowSamples b s q u z) (ξ : Cn d)
    (hξ : ∀ i k, fderiv ℂ (fun y ↦ (u y).eval (A.detSection (Function.update a i k)) /
      (u y).eval (A.detSection a)) z ξ = 0) : ξ = 0 := by
  classical
  by_contra hξ₀
  let S := Finset.univ.filter fun j ↦ ξ j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hξ₀
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := S.max' hS
  have hi : ξ i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  obtain ⟨L,w,hL,hw⟩ := hs i
  let f := fun y ↦ pivotFrame b p (q y) (s i).1 (s i).2.1
  have hf : DifferentiableAt ℂ f z :=
    (pivotFrame_section hq h hp (s i).1 (s i).2.1).hol.differentiableAt
  have hv := (L.hasFDerivAt.comp z hf.hasFDerivAt).const_add w
  have hk := A.ker_jet_of_ray_samples hu ha hv.differentiableAt ξ hξ
    (fun j hj ↦ hw j (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)))
  rw [hv.fderiv] at hk
  have hrow := hL (fderiv ℂ f z ξ) (fun k ↦ pivotFrame_derivative hq h hp _ _ k ξ) hk
  have hi' : (fun y ↦ graphCoordinate b B (q y) (s i).index / graphCoordinate b B (q y) p)
      =ᶠ[𝓝 z] fun y : Cn d ↦ y i := he.mono fun _ hy ↦ hy i
  apply hi
  have hid : fderiv ℂ (fun y : Cn d ↦ y i) z ξ = ξ i := by
    change fderiv ℂ (fun y : Cn d ↦ id y i) z ξ = ξ i
    rw [fderiv_apply (Φ := id) (differentiableAt_id (𝕜 := ℂ) (x := z)) i, fderiv_id]
    rfl
  rw [← hid, ← hi'.fderiv_eq, exchange_derivative hq h hp]
  exact hrow

end ExchangeReadouts

end Higgs.Plucker.Block

namespace Higgs
open Plucker
variable {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π] {D : Set T.X}
    {E : ModSh.{0,0,0} T.X.𝒪} {C : Grading (logCotangent T.π D) E} {H : T.X.Line}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B : Flag M} {l m n : ℕ} {p : System.Index B l} {s : Fin n → Exchange p}
    {b : Basis (Fin l) ℂ V} {q : Cn n → Flag M} {z : Cn n} {u : Cn n → T.ratPt}
    {a : Fin m → H.toMod.Hom C.source}
    {e : Basis (Fin n) (T.X.Os (u z).val.support) (logCotangent T.π D (u z).val.support)}
    {R : Fin m → V →ₗ[ℂ] V}

/-- Conditional comparison with one actual logarithmic contraction. A single
central graph formula gives generation and a pivot of this block. The sampled
rows may come from different jumps, of arbitrary ranks. -/
theorem big_log_of_row_samples (hn : n = dim T.X) (hD : SNC T.π D) (hu : HolAt u z)
    (hq : HolAt q z) (hh : Horizontal (fun w ↦ (q w).fil) z)
    (h : q z ∈ B.hood) (hp : graphCoordinate b B (q z) p ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, ∀ i, graphCoordinate b B (q y) (s i).index / graphCoordinate b B (q y) p = y i)
    (hf : GraphFormula q z (u z).val C.contraction e
      (fun i ↦ ModSh.lineCoeff (a i) (u z).val.support) R)
    (hs : (C.pluckerBlock hD a).RowSamples b s q (fun w ↦ (u w).val) z)
    (hH : QEff H) : Big (logCanonical T.π D) := by
  subst n
  have hid : (fun y i ↦ graphCoordinate b B (q y) (s i).index / graphCoordinate b B (q y) p)
      =ᶠ[𝓝 z] id := he.mono fun _ hy ↦ funext hy
  have hi := invisible_eq_bot_of_exchange hq h hp s (by
    rw [hid.fderiv_eq, fderiv_id]; exact Function.surjective_id)
  let A := C.pluckerBlock hD a
  obtain ⟨k,hk⟩ := A.exists_ne (x := (u z).val) (hf.generates_pluckerBlock (a := a) hD hh hi)
  have hbig : Big A.line := A.big_of_exchange_kernel hu hk
    (A.exchange_kernel_eq_zero (u := fun w ↦ (u w).val) (regAt_subtype_val.comp hu) hk hq h hp he hs)
  change Big ((logCotangent T.π D).detLine / H ^ dim T.X) at hbig
  apply (sncn_of_dim hD).logCanonical_iso.big_iff.mpr
  simpa only [div_mul_cancel] using hbig.mul_qEff (hH.pow (dim T.X))

end Higgs

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
attribute [local instance] FinitePatch.sm FinitePatch.irr
open Higgs

/-- The point of the model, the logarithmic data and the comparison may be
chosen *after* taking exchange charts. No extra local period lift, immersion
point, algebraic pivot or equality of Plücker evaluations is supplied.
The central graph formula, row incidences and positivity are still assumptions. -/
theorem exists_plucker_contraction_test (x : P.O.ratPt) {l : ℕ} (b : Basis (Fin l) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (p : System.Index B l) (s : Fin n → Exchange p),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x p ≠ 0 ∧
      ∀ U ∈ 𝓝 x, ∃ c : Analytic.Chart P.O.ratPt (Cn n),
        c.source.Nonempty ∧ c.source ⊆ U ∩ D.W ∧
        (∀ y ∈ c.source, D.coordinate b y p ≠ 0 ∧
          ∀ i, c y i = D.coordinate b y (s i).index / D.coordinate b y p) ∧
        ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
          (j : P.O ⟶ T) [IsOpenImmersion j.hom] {Z : Set T.X} (hZ : SNC T.π Z)
          {E : ModSh.{0,0,0} T.X.𝒪} (C : Grading (logCotangent T.π Z) E)
          {K : T.X.Line} {m : ℕ} (a : Fin m → K.toMod.Hom C.source) (z : Cn n),
          z ∈ c.target →
          let t := (j.pt (c.symm z)).val
          (∃ (e : Basis (Fin n) (T.X.Os t.support) (logCotangent T.π Z t.support))
             (R : Fin m → V →ₗ[ℂ] V), GraphFormula (D.flag ∘ c.symm) z t C.contraction e
               (fun i ↦ ModSh.lineCoeff (a i) t.support) R) →
          (C.pluckerBlock hZ a).RowSamples b s (D.flag ∘ c.symm) (fun w ↦ (j.pt (c.symm w)).val) z →
          QEff K → Big (logCanonical T.π Z) := by
  obtain ⟨B,D,p,s,hh,hp,hs⟩ := F.exists_plucker_exchange_charts x b
  refine ⟨B,D,p,s,hh,hp,?_⟩
  intro U hU
  obtain ⟨c,hc,hsub,hne,he,_⟩ := hs U hU
  refine ⟨c,hc,hsub,fun y hy ↦ ⟨hne y hy,he y hy⟩,?_⟩
  intro T _ _ _ j _ Z hZ E C K m a z hz t hf hr hK
  obtain ⟨e,R,hf⟩ := hf
  have hd : T.π.rdim (j.pt (c.symm z)).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (j.pt (c.symm z)).val.support]
    simp
  have hT := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (j.pt (c.symm z))
  rw [hd] at hT
  have hn : dim P.O.X = dim T.X := HasDim.unique
    (show HasDim (c.symm z) (dim P.O.X) from ⟨c,c.map_target hz⟩)
    ((j.holIsoAt_pt (c.symm z)).hasDim_iff.mpr hT)
  have hD := (hsub (c.map_target hz)).2
  refine big_log_of_row_samples (C := C) (a := a) (u := j.pt ∘ c.symm) (q := D.flag ∘ c.symm)
    hn hZ ((j.regAt_pt _).comp (c.symm_regAt hz)) ((D.hol _ hD).comp (c.symm_regAt hz))
    (hh c z hz hD) (D.hood _ hD) (hne _ (c.map_target hz)) ?_ hf hr hK
  filter_upwards [c.open_target.eventually_mem hz] with w hw
  exact fun i ↦ (he _ (c.map_target hw) i).symm.trans (congrFun (c.right_inv hw) i)

end SelectedFrame

namespace Higgs
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n k : ℕ} {F : Cn n → Flag M} {z : Cn n}
  {Z : Scheme.{0}} {N E : ModSh.{0,0,0} Z.𝒪} {ω : E.Hom N} {x : Z.pt ℂ}
  {b : Basis (Fin n) (Z.Os x.support) (N x.support)} {a : Fin k → E x.support}

/-! ### Constructing the graph comparison from local algebraic columns

The comparison operators need not be guessed.  Differentiate the common
ambient lift, then factor that *one* lowering map through the values of the
columns.  In particular a single surjective stalk suffices for a whole chart
of comparisons, with fixed locally regular preimages, not global sections.
-/

/-- On each step, the graph derivative and the derivative of the common
ambient frame have the same image in the quotient by the step. -/
theorem Plucker.graph_sub_lowering_mem (hh : Horizontal (fun y ↦ (F y).fil) z)
    (u : Cn n) {p : ℤ} {v : V} (hv : v ∈ (F z).fil p) :
    fderiv ℂ (fun y ↦ (F z).graph (F y) p) z u v - lowering F z u v ∈ (F z).fil p := by
  let s := fun y ↦ flagLift (F z) (F y) v
  have hs : IsSection (fun y ↦ (F y).fil) z p s := by
    refine ⟨?_,Eventually.of_forall fun _ ↦ flagLift_mem _ _ hv⟩
    simp only [s,flagLift_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ (hh.section_graph (F z).mem_hood i ((F z).Q i v)).hol
  have he : s z = v := by rw [show s z = flagLift (F z) (F z) v from rfl,flagLift_self]; rfl
  rw [hh.fderiv_graph_of_section (F z).mem_hood hs u v (by rw [he]),
    show fderiv ℂ s z u = lowering F z u v from flagLift_derivative hh u v, sub_right_comm,
    sub_self, zero_sub]
  exact Submodule.neg_mem _ ((F z).graph_mem _ _ _)

/-- If the chosen contracted germs form the coframe, the comparison
operators are the actual lowering operators on the coordinate vectors. -/
theorem GraphFormula.of_preimages (hh : Horizontal (fun y ↦ (F y).fil) z)
    {v : Fin n → E x.support} (hv : ∀ j, b j = ω x.support (v j)) :
    GraphFormula F z x ω b v (fun j ↦ lowering F z (Pi.basisFun ℂ (Fin n) j)) := by
  intro j p w hw
  simp only [← hv, Basis.repr_self_apply, apply_ite x.evalOs, map_one, map_zero, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact graph_sub_lowering_mem hh _ hw

/-- A surjection at one stalk gives a fixed finite list of locally regular
source sections. Their images are bases at every point of an open neighbourhood.
This does not require local freeness or finite presentation of the source. -/
theorem exists_local_preimages (hn : N.VBOfRank n) {t : Z} (ht : Function.Surjective (ω t)) :
    ∃ v : Fin n → E.Raw, ∀ᶠ y in 𝓝 t, (∀ i, E.RegAt y (v i)) ∧
      ∃ e : Basis (Fin n) (Z.Os y) (N y), ∀ i, e i = ω y (v i y) := by
  obtain ⟨e⟩ := hn.exists_basis t
  choose u hu using fun i ↦ ht (e i)
  choose v hv ev using fun i ↦ E.exists_regAt (u i)
  have hm (i) : e i = ω.rawMap (v i) t := by
    change e i = ω t (v i t)
    rw [ev,hu]
  refine ⟨v,?_⟩
  filter_upwards [eventually_all.mpr fun i ↦ (hv i).eventually,
    (hn.fp t).eventually_basis (fun i ↦ ω.regAt (hv i)) e hm] with y hy hb
  exact ⟨hy,hb⟩

/-- The actual rectangular family of contracted germs, read on the tangent
space using the specified coframe. No choice of independent columns. -/
def Plucker.columnRead (x : Z.pt ℂ) (ω : E.Hom N)
    (b : Basis (Fin n) (Z.Os x.support) (N x.support)) (a : Fin k → E x.support) :
    Cn n →ₗ[ℂ] Cn k where
  toFun u i := readForm (N := N) x b (ω x.support (a i)) u
  map_add' u v := by
    funext i
    simp only [readForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t u := by
    funext i
    simp only [readForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- For fixed columns, any graph formula forces their common null directions
to be invisible to the period map, even at points of nonmaximal rank. -/
theorem GraphFormula.ker_columnRead_le {R : Fin k → V →ₗ[ℂ] V}
    (hf : GraphFormula F z x ω b a R) (hh : Horizontal (fun y ↦ (F y).fil) z) :
    (columnRead x ω b a).ker ≤ invisible (fun y ↦ (F y).fil) z := by
  obtain ⟨T,hT,_⟩ := exists_degreeLift hh (univ_mem : (Set.univ : Set (Cn n)) ∈ 𝓝 z)
  intro u hu
  have h0 (i : Fin k) : readForm (N := N) x b (ω x.support (a i)) u = 0 :=
    congrFun (LinearMap.mem_ker.mp hu) i
  apply hT.invisible_of_derivative hh
  intro p v hv
  simpa only [h0,zero_smul,Finset.sum_const_zero,sub_zero] using
    (hf.degreeFormula hh hT).apply u p v hv

/-- Conversely, the comparison can be realized by *actual* lowering operators
in tangent directions, with no freeness, immersion or rank restriction. -/
theorem Plucker.exists_lowering_of_ker_columnRead_le (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hk : (columnRead x ω b a).ker ≤ invisible (fun y ↦ (F y).fil) z) :
    ∃ w : Fin k → Cn n, GraphFormula F z x ω b a (fun i ↦ lowering F z (w i)) := by
  let r := columnRead x ω b a
  obtain ⟨s,hs⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨t,ht⟩ := LinearMap.exists_extend s
  have he (u : Cn n) : lowering F z (t (r u)) = lowering F z u := by
    have htr : t (r u) = s (r.rangeRestrict u) := LinearMap.congr_fun ht (r.rangeRestrict u)
    have hr : r (s (r.rangeRestrict u)) = r u :=
      congrArg Subtype.val (LinearMap.congr_fun hs (r.rangeRestrict u))
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, lowering_ker hh]
    apply hk
    change r (t (r u) - u) = 0
    rw [map_sub,htr,hr,sub_self]
  refine ⟨fun i ↦ t (Pi.basisFun ℂ (Fin k) i),?_⟩
  intro j p v hv
  have hj := graph_sub_lowering_mem hh (Pi.basisFun ℂ (Fin n) j) hv
  rw [← he, ← (Pi.basisFun ℂ (Fin k)).sum_repr (r (Pi.basisFun ℂ (Fin n) j)),
    map_sum, map_sum, LinearMap.sum_apply] at hj
  simpa [r,columnRead,readForm,Pi.single_apply] using hj

/-- Exact criterion for the existence of the graph comparison on a fixed
rectangular family. In particular no equality of algebraic and period minors
is required for this first-order statement. -/
theorem graphFormula_iff_ker_columnRead_le (hh : Horizontal (fun y ↦ (F y).fil) z) :
    (∃ R, GraphFormula F z x ω b a R) ↔
      (columnRead x ω b a).ker ≤ invisible (fun y ↦ (F y).fil) z := by
  constructor
  · rintro ⟨R,hR⟩
    exact hR.ker_columnRead_le hh
  · intro h
    obtain ⟨w,hw⟩ := exists_lowering_of_ker_columnRead_le hh h
    exact ⟨_,hw⟩

/-- Stalk generation detects every tangent direction in the chosen coframe.
This implication does not use the period map. -/
theorem Plucker.ker_columnRead_eq_bot_of_span
    (hs : Submodule.span (Z.Os x.support) (Set.range (ω x.support ∘ a)) = ⊤) :
    (columnRead x ω b a).ker = ⊥ := by
  apply bot_unique
  intro u hu
  have hz (m : N x.support) : readForm (N := N) x b m u = 0 := by
    have hm : m ∈ Submodule.span (Z.Os x.support) (Set.range (ω x.support ∘ a)) := by
      rw [hs]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i,rfl⟩ := hm
      exact congrFun (LinearMap.mem_ker.mp hu) i
    | zero => simp [readForm]
    | add m m' _ _ h h' =>
      simp only [readForm,map_add,Finsupp.add_apply,add_mul,Finset.sum_add_distrib] at *
      rw [h,h',add_zero]
    | smul t m _ h =>
      simp only [readForm,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,mul_assoc,
        ← Finset.mul_sum] at *
      rw [h,mul_zero]
  rw [Submodule.mem_bot]
  funext j
  simpa only [readForm,Basis.repr_self_apply,apply_ite x.evalOs,map_one,map_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Pi.zero_apply] using hz (b j)

/-- On the immersive locus the comparison for the given columns is exactly
stalk generation, not the stronger full Plücker evaluation identity. -/
theorem graphFormula_iff_span_of_immersive (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hi : invisible (fun y ↦ (F y).fil) z = ⊥) :
    (∃ R, GraphFormula F z x ω b a R) ↔
      Submodule.span (Z.Os x.support) (Set.range (ω x.support ∘ a)) = ⊤ := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨j,e,_,he⟩ := hR.basis hh hi
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨j i,(he i).symm⟩
  · intro h
    apply (graphFormula_iff_ker_columnRead_le hh).mpr
    rw [ker_columnRead_eq_bot_of_span h]
    exact bot_le

/-- At any pivot, including a rank-drop point, one may check the criterion
using just the normalized single exchanges of this flag. -/
theorem graphFormula_iff_exchange_vanish {B : Flag M} {l : ℕ} {p : System.Index B l}
    {e : Basis (Fin l) ℂ V} (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hq : HolAt F z) (h : F z ∈ B.hood) (hp : graphCoordinate e B (F z) p ≠ 0) :
    (∃ R, GraphFormula F z x ω b a R) ↔ ∀ u ∈ (columnRead x ω b a).ker, ∀ s : Exchange p,
      fderiv ℂ (fun y ↦ graphCoordinate e B (F y) s.index / graphCoordinate e B (F y) p) z u = 0 := by
  rw [graphFormula_iff_ker_columnRead_le hh]
  exact ⟨fun h₁ u hu ↦ (invisible_iff_exchange hq h hp u).mp (h₁ hu),
    fun h₁ u hu ↦ (invisible_iff_exchange hq h hp u).mpr (h₁ u hu)⟩

/-- For the logarithmic contraction and a *prescribed* rectangular family,
existence of all local comparison data at an immersive point is precisely
nonvanishing of one of its own maximal minors. This is only a pointwise test. -/
theorem graphFormula_iff_contraction_minor {T : SchFT ℂ} [IsIntegral T.X] {D : Set T.X}
    {E' : ModSh.{0,0,0} T.X.𝒪} {C : Grading (logCotangent T.π D) E'} {K : T.X.Line}
    {t : T.X.pt ℂ} {c : Fin k → K.toMod.Hom C.source}
    (hn : n = dim T.X) (hD : SNC T.π D) (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hi : invisible (fun y ↦ (F y).fil) z = ⊥) :
    (∃ (e : Basis (Fin n) (T.X.Os t.support) (logCotangent T.π D t.support))
       (R : Fin k → V →ₗ[ℂ] V), GraphFormula F z t C.contraction e
         (fun i ↦ ModSh.lineCoeff (c i) t.support) R) ↔
      ∃ j, t.eval ((C.pluckerBlock hD c).detSection j) ≠ 0 := by
  subst n
  rw [← Block.generates_iff_exists_ne]
  constructor
  · rintro ⟨e,R,hR⟩
    exact hR.generates_pluckerBlock (a := c) hD hh hi
  · intro hg
    obtain ⟨e⟩ := (sncn_of_dim hD).logCot.exists_basis t.support
    exact ⟨e,(graphFormula_iff_span_of_immersive hh hi).mpr hg⟩

section ComparisonOpen
variable {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}
    {c : Analytic.Chart X (Cn n)} {u : Cn n → Z.pt ℂ} {liesOver : X → Z.pt ℂ → Prop}

/-- No comparison operators, holomorphic coframe, or regular sections are
inputs. On one neighbourhood choose a single list of regular germs whose
images serve as the moving coframe. Only the support map must be continuous
at the centre; the comparison itself is with a horizontal flag. -/
theorem ChartComparison.of_surjective (hn : N.VBOfRank n) (hh : ChartHorizontal A q)
    (hc : ∀ᶠ y in 𝓝 z, y ∈ c.target ∩ c.symm ⁻¹' A)
    (hu : ContinuousAt (fun y ↦ (u y).support) z)
    (hl : ∀ᶠ y in 𝓝 z, liesOver (c.symm y) (u y)) (hs : Function.Surjective (ω (u z).support)) :
    ChartComparison A q n ω liesOver := by
  obtain ⟨v,hv⟩ := exists_local_preimages hn hs
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (hc.and (hl.and (hu.eventually hv)))
  refine ⟨c,U,ho,⟨z,hz⟩,fun _ h ↦ (hU h).1,fun i ↦ ω.rawMap (v i),n,v,?_⟩
  intro y hy
  obtain ⟨⟨ht,ha⟩,hl',hr,e,he⟩ := hU hy
  exact ⟨u y,e,_,hl',fun i ↦ ⟨ω.regAt (hr i),he i⟩,hr,
    GraphFormula.of_preimages (F := q ∘ c.symm) (hh c y ht ha) he⟩

end ComparisonOpen

end Higgs

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
attribute [local instance] FinitePatch.sm FinitePatch.irr
open Higgs
variable {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X]
    {j : P.O ⟶ T} [IsOpenImmersion j.hom] {N E : ModSh.{0,0,0} T.X.𝒪}
    {ω : E.Hom N} {i : J.obj.ratPt}

/-- Over the actual selected open, a single surjective stalk supplies
both the chart and a comparison with the given horizontal representative.
The chart is made on the atlas by inverting the *specified* immersion. -/
theorem chartComparison_of_stalk (hn : N.VBOfRank (dim T.X)) {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) (hs : Function.Surjective (ω (j.pt (F.B.base u)).val.support)) :
    ChartComparison (F.A i) (F.q i) (dim T.X) ω (overOpen F.B j) := by
  rw [F.obj] at hi
  rw [F.base] at hs
  obtain ⟨d,hd,he,hsub⟩ := (P.v.holIsoAt_pt u).exists_chart_subset
    (((F.opened i).preimage (P.v.continuous_pt _)).mem_nhds hi)
  have hT := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (j.pt (P.g.pt u))
  have ht : T.π.rdim (j.pt (P.g.pt u)).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (j.pt (P.g.pt u)).val.support]
    simp
  rw [ht] at hT
  obtain ⟨c,hc⟩ := (P.v.holIsoAt_pt u).hasDim_iff.mp ((P.g.holIsoAt_pt u).hasDim_iff.mpr
    ((j.holIsoAt_pt (P.g.pt u)).hasDim_iff.mpr hT))
  let z := c (P.v.pt u)
  have hz : z ∈ c.target := c.map_source hc
  have h0 : c.symm z = P.v.pt u := c.left_inv hc
  have hd' : c.symm z ∈ d.target := by rw [h0,← he]; exact d.map_source hd
  let r := fun y ↦ d.symm (c.symm y)
  let v := fun y ↦ (j.pt (P.g.pt (r y))).val
  have hr : r z = u := by simp only [r,h0,← he,d.left_inv hd]
  have hu : HolAt v z := regAt_subtype_val.comp ((j.regAt_pt _).comp ((P.g.regAt_pt _).comp
    ((d.symm_regAt hd').comp (c.symm_regAt hz))))
  have hnz := (c.symm_regAt hz).continuousAt.eventually (d.open_target.eventually_mem hd')
  have hrv (y) (hy : c.symm y ∈ d.target) : P.v.pt (r y) = c.symm y := by
    rw [← he]; exact d.right_inv hy
  refine ChartComparison.of_surjective (c := c) (z := z) (u := v) hn (F.horizontal i)
    ?_ (Scheme.pt.continuous_support.continuousAt.comp hu.continuousAt) ?_ ?_
  · filter_upwards [c.open_target.eventually_mem hz,hnz] with y hy hy'
    refine ⟨hy,?_⟩
    change c.symm y ∈ F.A i
    rw [← hrv y hy']
    exact hsub (d.map_target hy')
  · filter_upwards [hnz] with y hy
    refine ⟨r y,?_,?_⟩
    · rw [F.obj]; exact hrv y hy
    · rw [F.base]
  · change Function.Surjective (ω (j.pt (P.g.pt (r z))).val.support)
    rw [hr]; exact hs

/-- Surjectivity at the generic point gives a comparison on *each* prescribed
period chart. First meet the fixed finite patch in that chart, then use the
open map to the model to meet the common Zariski basis locus. -/
theorem chartComparison_of_generic (j : P.O ⟶ T) [IsOpenImmersion j.hom]
    (hn : N.VBOfRank (dim T.X)) (hg : Function.Surjective (ω (genericPoint T.X)))
    (i : J.obj.ratPt) : ChartComparison (F.A i) (F.q i) (dim T.X) ω (overOpen F.B j) := by
  obtain ⟨v,hv⟩ := exists_local_preimages hn hg
  obtain ⟨U,hU,ho,hg'⟩ := mem_nhds_iff.mp hv
  have hd := T.dense_complex_pt_open (Sp.pt (.id ℂ)) ho (ho.dense ⟨_,hg'⟩)
  have hp := J.obj.dense_complex_pt_open (Sp.pt (.id ℂ))
    (IsOpenImmersion.isOpen_range P.v.hom) P.dense
  obtain ⟨y,hy,hm⟩ := hp.inter_open_nonempty _ (F.opened i) ⟨i,F.mem i⟩
  obtain ⟨w,rfl⟩ := (P.v.mem_range_analytic_pt y).mpr hm
  let A := F.B.obj ⁻¹' F.A i
  have hA : IsOpen A := (F.opened i).preimage F.B.cont
  have hw : w ∈ A := by change F.B.obj w ∈ F.A i; rw [F.obj]; exact hy
  have hop : IsOpenMap (j.pt : P.O.ratPt → T.ratPt) :=
    (HolIsoAt.isLocalHomeomorph j.holIsoAt_pt).isOpenMap
  obtain ⟨_,⟨t,⟨u,hu,rfl⟩,rfl⟩,ht⟩ := hd.inter_open_nonempty _
    (hop _ (F.B.etale.isOpenMap A hA)) ⟨_,F.B.base w,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨_,b,hb⟩ := hU ht
  refine F.chartComparison_of_stalk (j := j) (u := u) hn hu ?_
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact ⟨_,(hb l).symm⟩

/-- For the genuine algebraic grading, all the existential analytic comparison
data on an original selected chart are equivalent to generic separation. -/
theorem chartComparison_iff_separates (j : P.O ⟶ T) [IsOpenImmersion j.hom]
    (hn : N.VBOfRank (dim T.X)) (C : Grading N E) (i : J.obj.ratPt) :
    ChartComparison (F.A i) (F.q i) (dim T.X) C.contraction (overOpen F.B j) ↔
      C.Separates := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,hs⟩ := h.stalk (F.horizontal i) (F.immersion i)
    exact C.separates_of_stalk hn hs
  · intro h
    exact F.chartComparison_of_generic j hn (C.surjective h) i

end SelectedFrame

/-! ### Single-point tests with the actual graded tensors

In an exchange chart we compute the leading source and transverse target of
each selected coordinate. For the algebraic comparison we expand the tensors
in a local basis, so we never specialize a generic functional or require the
given pairing to remain perfect at the chosen point.
-/

namespace Higgs
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {n : ℕ} {F : Cn n → Flag M} {z : Cn n}
  {Z : Scheme.{0}} {N E : ModSh.{0,0,0} Z.𝒪} {x : Z.pt ℂ}
  {b : Basis (Fin n) (Z.Os x.support) (N x.support)}
open scoped TensorProduct
variable [IsIntegral Z] {P A : ModSh.{0,0,0} Z.𝒪} {C : Grading N E}
local notation "ηₚ" => genericPoint Z

variable {B : Flag M} {m : ℕ} {c : Basis (Fin m) ℂ V} {p : System.Index B m}

/-- The particular scalar functional on the next grade selected by a single
exchange. Its kernel contains the entire current step. -/
def Plucker.exchangeRead (c : Basis (Fin m) ℂ V) (Q : Flag M) (s : Exchange p) :
    V →ₗ[ℂ] ℂ := (c.coord s.2.2.val).comp (transverse c p Q s.1)

/-- A proper exchange is a single matrix entry of the genuine lowering map.
The source vector is the leading part of the normalized moving row. -/
theorem Plucker.exchange_derivative_lowering (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hq : HolAt F z) (h : F z ∈ B.hood) (hp : graphCoordinate c B (F z) p ≠ 0)
    (s : Exchange p) (u : Cn n) :
    fderiv ℂ (fun y ↦ graphCoordinate c B (F y) s.index / graphCoordinate c B (F y) p) z u =
      exchangeRead c (F z) s (lowering F z u
        ((F z).Q s.1.val (pivotFrame c p (F z) s.1 s.2.1))) := by
  let r := fun y ↦ pivotFrame c p (F y) s.1 s.2.1
  have hr := pivotFrame_section hq h hp s.1 s.2.1
  have he := LinearMap.congr_fun (graph_derivative_block hh s.1.val u) (r z)
  change fderiv ℂ (fun y ↦ (F z).graph (F y) s.1.val) z u (r z) =
    lowering F z u ((F z).Q s.1.val (r z)) at he
  rw [hh.fderiv_graph_of_section (F z).mem_hood hr u (r z) rfl] at he
  rw [exchange_derivative hq h hp]
  change c.coord s.2.2.val (fderiv ℂ r z u) = c.coord s.2.2.val
    (transverse c p (F z) s.1 (lowering F z u ((F z).Q s.1.val (r z))))
  rw [← he,map_sub,transverse_zero h hp s.1 ((F z).graph_mem _ _ _),sub_zero,
    transverse_fixed s.1 (fun j ↦ pivotFrame_derivative hq h hp s.1 s.2.1 j u)]

/-- On a chart made of proper exchange ratios, these particular lowering
entries recover the actual tangent coordinates, with no change of basis. -/
theorem Plucker.exchangeRead_lowering (hh : Horizontal (fun y ↦ (F y).fil) z)
    (hq : HolAt F z) (h : F z ∈ B.hood) (hp : graphCoordinate c B (F z) p ≠ 0)
    {s : Fin n → Exchange p} (hs : ∀ᶠ y in 𝓝 z, ∀ i,
      graphCoordinate c B (F y) (s i).index / graphCoordinate c B (F y) p = y i)
    (i : Fin n) (u : Cn n) : exchangeRead c (F z) (s i) (lowering F z u
      ((F z).Q (s i).1.val (pivotFrame c p (F z) (s i).1 (s i).2.1))) = u i := by
  have he : (fun y ↦ graphCoordinate c B (F y) (s i).index / graphCoordinate c B (F y) p)
      =ᶠ[𝓝 z] fun y ↦ y i := hs.mono fun _ hy ↦ hy i
  rw [← exchange_derivative_lowering hh hq h hp,he.fderiv_eq]
  exact DFunLike.congr_fun ((ContinuousLinearMap.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt
    (x := z)).fderiv u

namespace Grading
open ImmersedMetric

/-- Occurrence of a particular bundle map anywhere in the graded string.
The indices record the source and target, not choices of frames or pairings. -/
inductive Uses (θ : P.Hom (A.tensor N)) :
    {D : ModSh.{0,0,0} Z.𝒪} → Grading N D → Prop where
  | last (a : Arrow N P A) (h : a.θ = θ) : Uses θ (.last a)
  | head (a : Arrow N P A) (t : Grading N A) (h : a.θ = θ) : Uses θ (.cons a t)
  | tail {D T : ModSh.{0,0,0} Z.𝒪} (a : Arrow N D T) (t : Grading N T)
      (h : Uses θ t) : Uses θ (.cons a t)

variable {θ : P.Hom (A.tensor N)} {δ ε : Dual (Z.𝒪 (genericPoint Z)) (N (genericPoint Z))}

theorem Uses.tangent_eq (h : Uses θ C) (he : C.agree δ ε) :
    tangent θ (genericPoint Z) δ = tangent θ (genericPoint Z) ε := by
  induction h with
  | last a ha => rw [← ha]; exact he
  | head a t ha => rw [← ha]; exact he.1
  | tail a t _ ih => exact ih he.2

/-- Germs whose regular representatives admit the same generic reading in
both directions. The functional on the generic stalk need not specialize. -/
private def agreed (δ ε : Dual (Z.𝒪 (genericPoint Z)) (N (genericPoint Z))) (t : Z) :
    Submodule (Z.Os t) (N t) where
  carrier := {m | ∃ s : N.Raw, N.RegAt t s ∧ s t = m ∧
    δ (s (genericPoint Z)) = ε (s (genericPoint Z))}
  zero_mem' := ⟨0, N.regAt_zero t, rfl, (map_zero δ).trans (map_zero ε).symm⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,he⟩ ⟨s',hs',rfl,he'⟩
    refine ⟨s + s', hs.add hs', rfl, ?_⟩
    simp only [Pi.add_apply,map_add,he,he']
  smul_mem' := by
    rintro c _ ⟨s,hs,rfl,he⟩
    obtain ⟨r,hr,rfl⟩ := Z.𝒪.exists_regAt (x := t) c
    refine ⟨fun y ↦ r y • s y, hr.smul hs, rfl, ?_⟩
    rw [map_smul,map_smul,he]

/-- Expand a tensor along a basis of the first factor. No choice of basis of the
second factor or field hypothesis on the base is needed. -/
private theorem tensor_columns {R U W : Type} [CommRing R] [AddCommGroup U]
    [AddCommGroup W] [Module R U] [Module R W] {r : ℕ} (f : Basis (Fin r) R U)
    (t : U ⊗[R] W) : ∃ w : Fin r → W, t = ∑ i, f i ⊗ₜ[R] w i := by
  induction t using TensorProduct.inductionOn with
  | tmul v m =>
    refine ⟨fun i ↦ f.repr v i • m,?_⟩
    conv => lhs; rw [← f.sum_repr v,TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.smul_tmul ..
  | add a b ha hb =>
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨w,rfl⟩ := hb
    exact ⟨fun i ↦ v i + w i,by simp only [TensorProduct.tmul_add,Finset.sum_add_distrib]⟩

/-- Spread a single tensor expansion to the generic stalk, keeping the
coefficient sections fixed. Only the target of the arrow needs to be free locally. -/
private theorem Uses.columns (h : Uses θ C) (he : C.agree δ ε) {r : ℕ}
    (hA : A.VBOfRank r) (t : Z) (e : P t) :
    ∃ (b : Basis (Fin r) (Z.𝒪 t) (A t)) (w : Fin r → N t),
      θ t e = ∑ i, b i ⊗ₜ[Z.𝒪 t] w i ∧ ∀ i, w i ∈ agreed δ ε t := by
  obtain ⟨b⟩ := hA.exists_basis t
  obtain ⟨w,hw⟩ := tensor_columns b (show A t ⊗[Z.𝒪 t] N t from θ t e)
  obtain ⟨s,hs,es⟩ := P.exists_regAt e
  choose v hv ev using fun i ↦ A.exists_regAt (b i)
  choose u hu eu using fun i ↦ N.exists_regAt (w i)
  let T : Fin r → (A.tensor N).Raw := fun i y ↦ v i y ⊗ₜ[Z.𝒪 y] u i y
  have hr := (A.tensor N).regAt_sum (I := Finset.univ) (s := T)
    (fun i _ ↦ ModSh.regAt_tmul (hv i) (hu i))
  have ht : θ.rawMap s t = (∑ i, T i) t := by
    rw [Finset.sum_apply]
    change θ t (s t) = ∑ i, v i t ⊗ₜ[Z.𝒪 t] u i t
    simp only [es,eu,ev,hw]
  have hl := (θ.regAt hs).eventuallyEq hr ht
  have hb := (hA.fp t).eventually_basis hv b (fun i ↦ (ev i).symm)
  obtain ⟨f,hf⟩ := (hb.filter_mono (genericPoint_specializes t)).self_of_nhds
  have hg : θ ηₚ (s ηₚ) = ∑ i, f i ⊗ₜ[Z.𝒪 ηₚ] u i ηₚ := by
    have eq := (hl.filter_mono (genericPoint_specializes t)).self_of_nhds
    rw [Finset.sum_apply] at eq
    simp only [hf]
    exact eq
  have hp := LinearMap.congr_fun (h.tangent_eq he) (s ηₚ)
  unfold tangent at hp
  simp only [LinearMap.comp_apply,hg,map_sum,LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul] at hp
  refine ⟨b,w,hw,fun i ↦ ⟨u i,hu i,eu i,?_⟩⟩
  have heq := congrArg (f.coord i) hp
  simpa only [map_sum,map_smul,Basis.coord_apply,Basis.repr_self_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_ite_eq] using heq
private theorem eq_of_agreed_top (hn : N.VBOfRank n) {t : Z} (h : agreed δ ε t = ⊤) :
    δ = ε := by
  obtain ⟨e⟩ := hn.exists_os_basis t
  have hm (i : Fin n) : e i ∈ agreed δ ε t := by rw [h]; exact Submodule.mem_top
  choose s hs es he using fun i ↦ (show ∃ s : N.Raw,
    N.RegAt t s ∧ s t = e i ∧ δ (s ηₚ) = ε (s ηₚ) from hm i)
  have hu := (hn.fp t).eventually_basis hs e (fun i ↦ (es i).symm)
  obtain ⟨f,hf⟩ := (hu.filter_mono (genericPoint_specializes t)).self_of_nhds
  exact f.ext fun i ↦ by rw [hf,he]

/-- A tangent on the special fibre is tested against the tensors themselves,
not against a possibly degenerate specialization of the auxiliary pairing. -/
def TensorNull (C : Grading N E) (x : Z.pt ℂ) :
    letI := x.evalOs.toAlgebra
    (N x.support →ₗ[Z.Os x.support] ℂ) → Prop := by
  let := x.evalOs.toAlgebra
  exact fun d ↦ ∀ {P A : ModSh.{0,0,0} Z.𝒪} {θ : P.Hom (A.tensor N)}, Uses θ C →
    ∀ {r : ℕ}, A.VBOfRank r → ∀ e : P x.support,
      residueValue (A := N) (B := A) x d (θ x.support e) = 0

/-- Dual Nakayama at one complex point suffices for generic separation even
when the given pairings separate only at the generic point. -/
theorem separates_of_tensorNull (C : Grading N E) (hn : N.VBOfRank n) (x : Z.pt ℂ)
    (hi : letI := x.evalOs.toAlgebra
          ∀ d : N x.support →ₗ[Z.Os x.support] ℂ, C.TensorNull x d → d = 0) : C.Separates := by
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (Z.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  let := Module.Finite.of_basis (hn.exists_os_basis x.support).some
  intro δ ε he
  apply eq_of_agreed_top hn (t := x.support)
  rw [← Submodule.range_subtype (agreed δ ε x.support),
    ← Submodule.span_eq (LinearMap.range (agreed δ ε x.support).subtype)]
  apply IsLocalRing.span_eq_top_of_dual_field (A := Z.Os x.support) (K := ℂ)
    (v := (agreed δ ε x.support).subtype)
  intro d hd
  apply hi d
  intro P A θ ht r hA e
  obtain ⟨b,w,hw,hm⟩ := ht.columns he hA _ e
  have hz (i) : d (w i) = 0 := hd ⟨_,hm i⟩
  rw [hw,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change d (w i) ⊗ₜ[Z.Os x.support] b i = 0
  rw [hz,TensorProduct.zero_tmul]

/-- The coordinate directions of one fixed algebraic coframe, read in the
residue field at the comparison point. -/
def axis (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support)) (j : Fin n) :
    letI := x.evalOs.toAlgebra
    N x.support →ₗ[Z.Os x.support] ℂ := by
  let := x.evalOs.toAlgebra
  exact (Algebra.linearMap (Z.Os x.support) ℂ).comp (b.coord j)

omit [IsIntegral Z] in
/-- The full tensor evaluation is determined by the finitely many coordinate
readings. This uses a common cotangent coframe, not a functional on the whole
tensor chosen anew in each direction. -/
theorem residueValue_axes (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support))
    (t : A x.support ⊗[Z.Os x.support] N x.support) :
    letI := x.evalOs.toAlgebra
    ∀ d : N x.support →ₗ[Z.Os x.support] ℂ, residueValue (A := N) (B := A) x d t =
      ∑ j, d (b j) • residueValue (A := N) (B := A) x (axis (N := N) x b j) t := by
  let := x.evalOs.toAlgebra
  intro d
  induction t using TensorProduct.inductionOn with
  | add t t' h h' => simp only [map_add,h,h',smul_add,Finset.sum_add_distrib]
  | tmul a m =>
    have he : d m = ∑ j, d (b j) * axis (N := N) x b j m := by
      conv => lhs; rw [← b.sum_repr m,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,mul_comm]
      rfl
    simp only [residueValue_tmul]
    rw [he,TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.smul_tmul',smul_eq_mul]

/-- Compare just the upper triangular array of scalar entries at *one* point.
Each row uses one actual graded arrow and one source germ. Its target map must
be fixed across all tested directions of that row. No pairing or determinant
section on the model is supplied. -/
def ExchangeAxes (C : Grading N E) (x : Z.pt ℂ)
    (b : Basis (Fin n) (Z.Os x.support) (N x.support)) (c : Basis (Fin m) ℂ V)
    (s : Fin n → Exchange p) (F : Cn n → Flag M) (z : Cn n) : Prop :=
  ∀ i, ∃ (P A : ModSh.{0,0,0} Z.𝒪) (θ : P.Hom (A.tensor N)), Uses θ C ∧
    (∃ r, A.VBOfRank r) ∧ ∃ (e : P x.support) (R : Fiber A x →ₗ[ℂ] V), ∀ j, i ≤ j →
      exchangeRead c (F z) (s i) (R (residueValue (A := N) (B := A) x (axis (N := N) x b j)
        (θ x.support e))) = exchangeRead c (F z) (s i) (lowering F z (Pi.basisFun ℂ (Fin n) j)
          ((F z).Q (s i).1.val (pivotFrame c p (F z) (s i).1 (s i).2.1)))

/-- Upper triangular comparisons suffice even if every individual graded
map has a kernel and the originally supplied pairings degenerate here. -/
theorem separates_of_exchange_axes (hn : N.VBOfRank n)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hq : HolAt F z) (h : F z ∈ B.hood)
    (hp : graphCoordinate c B (F z) p ≠ 0) {s : Fin n → Exchange p}
    (hs : ∀ᶠ y in 𝓝 z, ∀ i,
      graphCoordinate c B (F y) (s i).index / graphCoordinate c B (F y) p = y i)
    (ha : C.ExchangeAxes x b c s F z) : C.Separates := by
  apply C.separates_of_tensorNull hn x
  let := x.evalOs.toAlgebra
  intro d hd
  apply b.ext
  intro i
  change d (b i) = 0
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨P,A,θ,ht,⟨r,hA⟩,e,R,hR⟩ := ha i
    have hz := hd ht hA e
    rw [residueValue_axes (A := A) (N := N) x b] at hz
    have he := congrArg (fun w ↦ exchangeRead c (F z) (s i) (R w)) hz
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
    rw [Finset.sum_eq_single i] at he
    · rw [hR i le_rfl,exchangeRead_lowering hh hq h hp hs] at he
      simpa using he
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj|hj
      · rw [ih j hj,zero_mul]
      · rw [hR j hj.le,exchangeRead_lowering hh hq h hp hs]
        simp [hji.symm]
    · simp

end Grading
end Higgs

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
attribute [local instance] FinitePatch.sm FinitePatch.irr
open Higgs

/-- The lift, pivot, list of exchanges and arbitrarily small chart are all
chosen before the algebraic model. A single point with compatible triangular
readings of the graded tensors then gives generic separation and comparison
on every original chart. No global sections or positivity follow here. -/
theorem exists_plucker_tensor_test (x : P.O.ratPt) {l : ℕ} (b : Basis (Fin l) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (p : System.Index B l) (s : Fin n → Exchange p),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x p ≠ 0 ∧
      ∀ U ∈ 𝓝 x, ∃ c : Analytic.Chart P.O.ratPt (Cn n),
        c.source.Nonempty ∧ c.source ⊆ U ∩ D.W ∧
        (∀ y ∈ c.source, D.coordinate b y p ≠ 0 ∧
          ∀ i, c y i = D.coordinate b y (s i).index / D.coordinate b y p) ∧
        ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] (j : P.O ⟶ T) [IsOpenImmersion j.hom]
          {N E : ModSh.{0,0,0} T.X.𝒪} (C : Grading N E), N.VBOfRank n →
          ∀ z ∈ c.target, let t := (j.pt (c.symm z)).val
          (∃ e : Basis (Fin n) (T.X.Os t.support) (N t.support),
            C.ExchangeAxes t e b s (D.flag ∘ c.symm) z) →
          C.Separates ∧ ∀ i, ChartComparison (F.A i) (F.q i) (dim T.X)
            C.contraction (overOpen F.B j) := by
  obtain ⟨B,D,p,s,hh,hp,hs⟩ := F.exists_plucker_exchange_charts x b
  refine ⟨B,D,p,s,hh,hp,?_⟩
  intro U hU
  obtain ⟨c,hc,hsub,hne,he,_⟩ := hs U hU
  refine ⟨c,hc,hsub,fun y hy ↦ ⟨hne y hy,he y hy⟩,?_⟩
  intro T _ _ j _ N E C hN z hz t ha
  obtain ⟨e,he'⟩ := ha
  have hD := (hsub (c.map_target hz)).2
  have hsep : C.Separates := by
    refine Grading.separates_of_exchange_axes hN (hh c z hz hD)
      ((D.hol _ hD).comp (c.symm_regAt hz)) (D.hood _ hD) (hne _ (c.map_target hz)) ?_ he'
    filter_upwards [c.open_target.eventually_mem hz] with w hw
    exact fun i ↦ (he _ (c.map_target hw) i).symm.trans (congrFun (c.right_inv hw) i)
  have hd : T.π.rdim (j.pt (c.symm z)).val.support = dim T.X := by
    unfold dim
    rw [← T.π.rdim_eq_dim (j.pt (c.symm z)).val.support]
    simp
  have hT := T.π.hasDim_an (y := Sp.pt (.id ℂ)) (j.pt (c.symm z))
  rw [hd] at hT
  have hn : dim P.O.X = dim T.X := HasDim.unique
    (show HasDim (c.symm z) (dim P.O.X) from ⟨c,c.map_target hz⟩)
    ((j.holIsoAt_pt (c.symm z)).hasDim_iff.mpr hT)
  exact ⟨hsep,fun i ↦ F.chartComparison_of_generic j (hn ▸ hN) (C.surjective hsep) i⟩

end SelectedFrame

/-! ### Base change of the actual cotangent contraction at one point

The period comparison is an identity on analytified sheaves.  To use it
on a special algebraic fibre we must contract the cotangent factor, rather
than allow an arbitrary family of functionals on the full tensor product.
The pullback coframe fixes this contraction uniquely.
-/
namespace Higgs.Grading
open ImmersedMetric Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open scoped TensorProduct
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 540000
variable {T : SchFT ℂ} {x : T.ratPt} {n : ℕ}
    {E P A N : ModSh.{0,0,0} T.X.𝒪} {P' A' : ModSh.{0,0,0} (HolSheaf T.ratPt)}
local notation "ρ" => T.π.anHolMap (Sp.pt (RingHom.id ℂ))
local notation "Λ" => RingSh.Map.pullMod (ρ) N

/-- Value of a holomorphic germ at the point of comparison. -/
abbrev germScalar (x : T.ratPt) : (HolSheaf T.ratPt) x →+* ℂ :=
  (HolRing.value (A := HolOs x)).toRingHom

/-- Directional evaluation on the actual pulled-back cotangent stalk. -/
def pulledDirection (x : T.ratPt) (b : Basis (Fin n) (T.X.Os x.val.support) (N x.val.support))
    (v : Cn n) : (Λ) x →ₛₗ[germScalar x] ℂ := by
  let := (germScalar x).toAlgebra
  let g := ((ρ).isBC_unitMod N x).basis b
  let f := g.constr ℂ v
  exact { toFun := f, map_add' := map_add f, map_smul' := map_smul f }

variable (b : Basis (Fin n) (T.X.Os x.val.support) (N x.val.support))

theorem pulledDirection_basis (v : Cn n) (i : Fin n) :
    pulledDirection (N := N) x b v ((ρ).unitMod N x (b i)) = v i := by
  let := (germScalar x).toAlgebra
  let g := ((ρ).isBC_unitMod N x).basis b
  have h : g i = (ρ).unitMod N x (b i) := IsBC.basis_apply _ _ _
  rw [← h]
  exact g.constr_basis ℂ v i

/-- The values on the algebraic coframe determine the entire analytic
functional; no linear extension on a complementary space is chosen. -/
theorem pulledDirection_unique {v : Cn n} {t : (Λ) x →ₛₗ[germScalar x] ℂ}
    (ht : ∀ i, t ((ρ).unitMod N x (b i)) = v i) :
    t = pulledDirection (N := N) x b v := by
  apply (((ρ).isBC_unitMod N x).basis b).ext
  intro i
  rw [IsBC.basis_apply]
  exact (ht i).trans (pulledDirection_basis (N := N) b v i).symm

theorem pulledDirection_unit : letI := x.val.evalOs.toAlgebra
    ∀ (d : N x.val.support →ₗ[T.X.Os x.val.support] ℂ) (w : N x.val.support),
      pulledDirection (N := N) x b (fun i ↦ d (b i)) ((ρ).unitMod N x w) = d w := by
  let := x.val.evalOs.toAlgebra
  intro d w
  rw [← b.sum_repr w, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ, map_smulₛₗ, pulledDirection_basis, map_smul]
  exact congrArg (fun c : ℂ ↦ c • d (b i)) (T.π.value_anHolMap x _)

section Target
variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The analytic target readout after the natural map to a complex fibre. -/
def readFibre (v : ModSh.Map (ρ) A A') (x : T.ratPt) (a : A' x →ₛₗ[germScalar x] W) :
    Fiber A x.val →ₗ[ℂ] W := by
  let := x.val.evalOs.toAlgebra
  let := Module.restrictScalars (T.X.Os x.val.support) ℂ W
  let := IsScalarTower.of_compHom (T.X.Os x.val.support) ℂ W
  let f : A x.val.support →ₗ[T.X.Os x.val.support] W :=
    { toFun := fun w ↦ a (v x w)
      map_add' := fun w y ↦ by rw [map_add,map_add]
      map_smul' := fun r w ↦ by
        rw [map_smulₛₗ,map_smulₛₗ]
        exact congrArg (fun c : ℂ ↦ c • a (v x w)) (T.π.value_anHolMap x r) }
  exact f.liftBaseChange ℂ

theorem readFibre_tmul (v : ModSh.Map (ρ) A A') (x : T.ratPt) (a : A' x →ₛₗ[germScalar x] W) :
    letI := x.val.evalOs.toAlgebra
    ∀ (c : ℂ) (w : A x.val.support),
      readFibre v x a (c ⊗ₜ[T.X.Os x.val.support] w) = c • a (v x w) := by
  let := x.val.evalOs.toAlgebra
  let := Module.restrictScalars (T.X.Os x.val.support) ℂ W
  let := IsScalarTower.of_compHom (T.X.Os x.val.support) ℂ W
  intro c w
  unfold readFibre
  exact LinearMap.liftBaseChange_tmul _ _ _ _

/-- Tensor evaluation on the analytic stalk, with *only* the direction
varying. Its target readout is fixed before the choice of tangent. -/
def pulledPair (x : T.ratPt) (a : A' x →ₛₗ[germScalar x] W)
    (t : (Λ) x →ₛₗ[germScalar x] ℂ) : (A'.tensor (Λ)) x →ₛₗ[germScalar x] W :=
  (TensorProduct.rid ℂ W).toLinearMap.comp (TensorProduct.map a t)

theorem pulledPair_tmul (a : A' x →ₛₗ[germScalar x] W) (t : (Λ) x →ₛₗ[germScalar x] ℂ)
    (w : A' x) (y : (Λ) x) :
    pulledPair (N := N) (A' := A') x a t (w ⊗ₜ[(HolSheaf T.ratPt) x] y) = t y • a w := by
  change (TensorProduct.rid ℂ W) (TensorProduct.map a t (w ⊗ₜ[(HolSheaf T.ratPt) x] y)) = _
  rw [TensorProduct.map_tmul,TensorProduct.rid_tmul]

/-- For any algebraic tensor the two ways around the specialization square
agree. The target map need not be injective, nor the pairing perfect. -/
theorem pulledPair_residue (v : ModSh.Map (ρ) A A') (a : A' x →ₛₗ[germScalar x] W) :
    letI := x.val.evalOs.toAlgebra
    ∀ (d : N x.val.support →ₗ[T.X.Os x.val.support] ℂ) (w : (A.tensor N) x.val.support),
      pulledPair (A' := A') (N := N) x a (pulledDirection (N := N) x b (fun i ↦ d (b i)))
          ((v.tensor ((ρ).unitMod N)) x w) =
        readFibre v x a (residueValue (A := N) (B := A) x.val d w) := by
  let := x.val.evalOs.toAlgebra
  intro d w
  change A x.val.support ⊗[T.X.Os x.val.support] N x.val.support at w
  induction w using TensorProduct.inductionOn with
  | add w y hw hy => rw [map_add,map_add,hw,hy,map_add,map_add]
  | tmul w y =>
    let t := pulledDirection (N := N) x b (fun i ↦ d (b i))
    rw [residueValue_tmul, readFibre_tmul]
    exact (congrArg (pulledPair (N := N) (A' := A') x a t)
      (v.tensor_tmul ((ρ).unitMod N) x w y)).trans
      ((pulledPair_tmul (N := N) (A' := A') a t (v x w) ((ρ).unitMod N x y)).trans
        (congrArg (fun c : ℂ ↦ c • a (v x w)) (pulledDirection_unit (N := N) b d y)))

end Target

variable [IsIntegral T.X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {F : Cn n → Flag M} {z : Cn n} {C : Grading N E}

/-- A square of stalk maps for a graded arrow and a period germ.  Only
source generation and commutation at the chosen point are needed.  The
target readout need not be faithful.  The cotangent comparison is the
canonical one above, not a collection of scalar tests on the fibre. -/
def PeriodSquare (C : Grading N E) (x : T.ratPt)
    (b : Basis (Fin n) (T.X.Os x.val.support) (N x.val.support))
    (F : Cn n → Flag M) (z : Cn n) (S : Submodule ℂ V) : Prop :=
  ∃ (P A : ModSh.{0,0,0} T.X.𝒪) (θ : P.Hom (A.tensor N)), Uses θ C ∧ A.VB ∧
    ∃ (P' A' : ModSh.{0,0,0} (HolSheaf T.ratPt))
      (u : ModSh.Map (ρ) P P') (v : ModSh.Map (ρ) A A')
      (η : P' x →ₗ[(HolSheaf T.ratPt) x] (A'.tensor (Λ)) x)
      (s : P' x →ₛₗ[germScalar x] V) (a : A' x →ₛₗ[germScalar x] V),
      IsBC ((ρ) x) (u x) ∧
      (∀ e : P x.val.support, η (u x e) = (v.tensor ((ρ).unitMod N)) x (θ x.val.support e)) ∧
      S ≤ Submodule.span ℂ (Set.range s) ∧
      ∀ y : Cn n, ∀ e : P' x,
        pulledPair (A' := A') (N := N) x a (pulledDirection (N := N) x b y) (η e) =
          lowering F z y (s e)

variable {b : Basis (Fin n) (T.X.Os x.val.support) (N x.val.support)}

/-- A null algebraic contraction annihilates the whole marked source
subspace.  First compare on the image of algebraic germs, then extend by
base change and finally pass to the complex span. -/
theorem PeriodSquare.ker_of_null {S : Submodule ℂ V} (h : C.PeriodSquare x b F z S) :
    letI := x.val.evalOs.toAlgebra
    ∀ d : N x.val.support →ₗ[T.X.Os x.val.support] ℂ, C.TensorNull x.val d →
      S ≤ LinearMap.ker (lowering F z (fun i ↦ d (b i))) := by
  let := x.val.evalOs.toAlgebra
  intro d hd
  obtain ⟨P,A,θ,ht,hA,P',A',u,v,η,s,a,hu,hcomm,hspan,hp⟩ := h
  let y : Cn n := fun i ↦ d (b i)
  let g := pulledPair (A' := A') (N := N) x a (pulledDirection (N := N) x b y)
  have he : g.comp η = 0 := by
    apply hu.ext
    intro e
    rw [LinearMap.comp_apply, hcomm]
    exact (pulledPair_residue (N := N) b v a d (θ x.val.support e)).trans
      (by rw [hd ht (rank_of_vb hA) e, map_zero]; rfl)
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨e,rfl⟩
  exact LinearMap.mem_ker.mpr ((hp y e).symm.trans (LinearMap.congr_fun he e))

/-- Only consecutive nonzero grades have to be compared. In particular
there is no requirement for a spurious last outgoing arrow at the bottom. -/
theorem separates_of_period_squares {k : ℕ} (hn : N.VBOfRank k)
    (hinj : Function.Injective (lowering F z))
    (hp : ∀ p ∈ M.steps, (F z).grade p ≠ ⊥ → (F z).grade (p-1) ≠ ⊥ →
      C.PeriodSquare x b F z ((F z).grade p)) : C.Separates := by
  apply C.separates_of_tensorNull hn x.val
  let := x.val.evalOs.toAlgebra
  intro d hd
  let y : Cn n := fun i ↦ d (b i)
  have hy : lowering F z y = 0 := by
    apply LinearMap.ext
    intro w
    rw [← (F z).sum_Q w,map_sum,LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro p hstep
    have hq := (F z).Q_mem p w
    by_cases h₁ : (F z).grade p = ⊥
    · rw [h₁, Submodule.mem_bot] at hq
      rw [hq, map_zero]
    by_cases h₂ : (F z).grade (p-1) = ⊥
    · have hl : lowering F z y ((F z).Q p w) ∈ (F z).grade (p-1) :=
        lowering_degree F z y p _ hq
      rwa [h₂,Submodule.mem_bot] at hl
    exact LinearMap.mem_ker.mp ((hp p hstep h₁ h₂).ker_of_null d hd hq)
  have hy0 : y = 0 := hinj (hy.trans (map_zero (lowering F z)).symm)
  exact b.ext fun i ↦ congrFun hy0 i

open Plucker

/-- In an exchange chart one needs only the source vectors actually used
by the chosen exchanges. No immersion, fibre functionals, or algebraic
coefficient tests have to be supplied at the comparison point. -/
theorem separates_of_exchange_squares {B : Flag M} {m k : ℕ}
    {c : Basis (Fin m) ℂ V} {p : System.Index B m} (hn : N.VBOfRank k)
    (hh : Horizontal (fun y ↦ (F y).fil) z) (hq : HolAt F z) (h : F z ∈ B.hood)
    (hp : graphCoordinate c B (F z) p ≠ 0) {s : Fin n → Exchange p}
    (hs : ∀ᶠ y in 𝓝 z, ∀ i,
      graphCoordinate c B (F y) (s i).index / graphCoordinate c B (F y) p = y i)
    (ha : ∀ i, ∃ S, C.PeriodSquare x b F z S ∧
      (F z).Q (s i).1.val (pivotFrame c p (F z) (s i).1 (s i).2.1) ∈ S) :
    C.Separates := by
  apply C.separates_of_tensorNull hn x.val
  let := x.val.evalOs.toAlgebra
  intro d hd
  apply b.ext
  intro i
  obtain ⟨S,hS,hw⟩ := ha i
  have hzero := LinearMap.mem_ker.mp (hS.ker_of_null d hd hw)
  change d (b i) = 0
  exact (exchangeRead_lowering hh hq h hp hs i (fun j ↦ d (b j))).symm.trans
    ((congrArg (exchangeRead c (F z) (s i)) hzero).trans (map_zero _))

section Interior
variable {D : Set T.X} {w : Fin n → T.X.Os x.val.support}
local notation "Ω₀" => RingSh.Map.pullMod (ρ) (cotangent T.π)
local notation "Ω₁" => RingSh.Map.pullMod (ρ) (logCotangent T.π D)
local notation "inc₀" => RingSh.Map.pullHom (ρ) (ModSh.Map.homId (logCotangent.inclusion T.π D))

/-- Outside the boundary ordinary coordinate differentials themselves form
a basis of logarithmic forms. No logarithmic chart at infinity is needed. -/
def interiorCoframe (hx : x.val.support ∉ D) (c : T.π.Chart x.val.support w) :
    Basis (Fin n) (T.X.Os x.val.support) (logCotangent T.π D x.val.support) := by
  let B := logCotangent.family T.π D
  have hu : (B.π.log.stalk x.val.support).IsStrict :=
    Prelog.Hom.IsStrict.of_trivial _
      (fun m ↦ (LogSch.trivialAt_units _ _ m).map _)
      (LogSch.trivialAt_divisorial T.X (U := Dᶜ) hx)
  exact B.strictBasis hu c

omit [IsIntegral T.X] in
theorem interiorCoframe_apply (hx : x.val.support ∉ D) (c : T.π.Chart x.val.support w)
    (i : Fin n) : interiorCoframe (x := x) hx c i = logCotangent.dx T.π D x.val.support (w i) :=
  (logCotangent.family T.π D).strictBasis_apply _ c i

omit [IsIntegral T.X] in
theorem pulledDirection_inclusion (hx : x.val.support ∉ D) (c : T.π.Chart x.val.support w)
    (y : Cn n) :
    (pulledDirection (N := logCotangent T.π D) x (interiorCoframe (x := x) hx c) y).comp
      ((inc₀) x) = pulledDirection (N := cotangent T.π) x (cotangent.basis c) y := by
  apply pulledDirection_unique
  intro i
  rw [LinearMap.comp_apply, cotangent.basis_apply, RingSh.Map.pullHom_unitMod]
  have he : (logCotangent.inclusion T.π D).homId x.val.support
      (cotangent.dx T.π x.val.support (w i)) = interiorCoframe (x := x) hx c i :=
    (logCotangent.inclusion_dx T.π D x.val.support (w i)).trans
      (interiorCoframe_apply (x := x) hx c i).symm
  exact (congrArg (fun t ↦ pulledDirection (N := logCotangent T.π D) x
    (interiorCoframe (x := x) hx c) y ((ρ).unitMod (logCotangent T.π D) x t)) he).trans
    (pulledDirection_basis (N := logCotangent T.π D) (interiorCoframe (x := x) hx c) y i)

omit [IsIntegral T.X] [FiniteDimensional ℂ V] in
/-- Contraction commutes with the ordinary-to-logarithmic inclusion on the
whole target tensor stalk. The coefficient sheaf is unrestricted. -/
theorem pulledPair_inclusion (hx : x.val.support ∉ D) (c : T.π.Chart x.val.support w)
    (a : A' x →ₛₗ[germScalar x] V) (y : Cn n) (r : (A'.tensor (Ω₀)) x) :
    pulledPair (A' := A') (N := logCotangent T.π D) x a
        (pulledDirection (N := logCotangent T.π D) x (interiorCoframe (x := x) hx c) y)
        (((inc₀) x).lTensor (A' x) r) =
      pulledPair (A' := A') (N := cotangent T.π) x a
        (pulledDirection (N := cotangent T.π) x (cotangent.basis c) y) r := by
  change A' x ⊗[(HolSheaf T.ratPt) x] (Ω₀) x at r
  induction r using TensorProduct.inductionOn with
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add]
  | tmul p t =>
    rw [LinearMap.lTensor_tmul, pulledPair_tmul, pulledPair_tmul]
    exact congrArg (fun k : ℂ ↦ k • a p)
      (LinearMap.congr_fun (pulledDirection_inclusion (x := x) hx c y) t)

/-- To produce a period square one may compare *ordinary* tensors on the
images of algebraic source germs. The analytic arrow is constructed by base
change; the extension to all analytic germs follows from the source basis.
No directional map on logarithmic forms occurs in the hypotheses. -/
theorem PeriodSquare.of_ordinary {C : Grading (logCotangent T.π D) E} {S : Submodule ℂ V}
    {θ : P.Hom (A.tensor (logCotangent T.π D))}
    (hx : x.val.support ∉ D) (c : T.π.Chart x.val.support w)
    (ht : Uses θ C) (hA : A.VB) {u : ModSh.Map (ρ) P P'} (hu : u.IsBC)
    (v : ModSh.Map (ρ) A A') (s : P' x →ₛₗ[germScalar x] V) (a : A' x →ₛₗ[germScalar x] V)
    (hs : S ≤ Submodule.span ℂ (Set.range s))
    (ho : ∀ e : P x.val.support, ∃ r : (A'.tensor (Ω₀)) x,
      ((inc₀) x).lTensor (A' x) r =
        (v.tensor ((ρ).unitMod (logCotangent T.π D))) x (θ x.val.support e) ∧
      ∀ y : Cn n, pulledPair (A' := A') (N := cotangent T.π) x a
        (pulledDirection (N := cotangent T.π) x (cotangent.basis c) y) r =
          lowering F z y (s (u x e))) :
    C.PeriodSquare x (interiorCoframe (x := x) hx c) F z S := by
  let l := v.tensor ((ρ).unitMod (logCotangent T.π D))
  let η := hu.baseChange l θ x
  refine ⟨P,A,θ,ht,hA,P',A',u,v,η,s,a,hu x,hu.baseChange_apply l θ x,hs,?_⟩
  intro y
  let g := pulledPair (A' := A') (N := logCotangent T.π D) x a
    (pulledDirection (N := logCotangent T.π D) x (interiorCoframe (x := x) hx c) y)
  have he : g.comp η = (lowering F z y).comp s := by
    apply (hu x).ext
    intro e
    obtain ⟨r,hr,he⟩ := ho e
    exact (congrArg g ((hu.baseChange_apply l θ x e).trans hr.symm)).trans
      ((pulledPair_inclusion (A' := A') (x := x) hx c a y r).trans (he y))
  exact fun e ↦ LinearMap.congr_fun he e

end Interior
end Higgs.Grading

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
attribute [local instance] FinitePatch.sm FinitePatch.irr
open Higgs

open Q478.Twelve.PolarizedDifferential

/-- Choose the analytic neighbourhoods and the *actual* period germ before
the algebraic model. On each smaller exchange chart the lowering is
injective in **any** smooth coordinates, not just in the exchange ratios.
For a log grading the only comparison required is a stalk square on the
successive nonzero grades at one interior point. -/
theorem exists_plucker_stalk_test (x : P.O.ratPt) {l : ℕ} (b : Basis (Fin l) ℂ V) :
    let n := dim P.O.X
    ∃ (B : Flag M) (D : PeriodData F.period x B) (p : System.Index B l) (s : Fin n → Exchange p),
      ChartHorizontal D.W D.flag ∧ D.coordinate b x p ≠ 0 ∧
      ∀ U ∈ 𝓝 x, ∃ c : Analytic.Chart P.O.ratPt (Cn n),
        c.source.Nonempty ∧ c.source ⊆ U ∩ D.W ∧
        (∀ y ∈ c.source, D.coordinate b y p ≠ 0 ∧
          ∀ i, c y i = D.coordinate b y (s i).index / D.coordinate b y p) ∧
        ∀ {k : ℕ} (d : Analytic.Chart P.O.ratPt (Cn k)) (z : Cn k),
          z ∈ d.target → d.symm z ∈ c.source →
          let Φ := D.flag ∘ d.symm
          Function.Injective (lowering Φ z) ∧
          ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] (j : P.O ⟶ T) [IsOpenImmersion j.hom]
            {Δ : Set T.X}, SNC T.π Δ → ∀ {E : ModSh.{0,0,0} T.X.𝒪}
            (C : Grading (logCotangent T.π Δ) E), let t := j.pt (d.symm z)
            ∀ (hx : t.val.support ∉ Δ) {w : Fin k → T.X.Os t.val.support}
              (a : T.π.Chart t.val.support w),
            (∀ q ∈ M.steps, (Φ z).grade q ≠ ⊥ → (Φ z).grade (q-1) ≠ ⊥ →
              C.PeriodSquare t (Grading.interiorCoframe (x := t) hx a) Φ z ((Φ z).grade q)) →
            C.Separates ∧ ∀ i, ChartComparison (F.A i) (F.q i) (dim T.X)
              C.contraction (overOpen F.B j) := by
  obtain ⟨B,D,p,s,hh,hp,hs⟩ := F.exists_plucker_exchange_charts x b
  refine ⟨B,D,p,s,hh,hp,?_⟩
  intro U hU
  obtain ⟨c,hc,hsub,hne,he,_⟩ := hs U hU
  refine ⟨c,hc,hsub,fun y hy ↦ ⟨hne y hy,he y hy⟩,?_⟩
  intro k d z hz hy Φ
  have hD := (hsub hy).2
  have hi : Function.Injective (lowering Φ z) := by
    let y := c (d.symm z)
    have hcy : y ∈ c.target := c.map_source hy
    have hdy : c.symm y = d.symm z := c.left_inv hy
    have hcD : c.symm y ∈ D.W := (hsub (c.map_target hcy)).2
    have hι : Function.Injective (lowering (D.flag ∘ c.symm) y) := by
      have hrat : ∀ᶠ t in 𝓝 y, ∀ i, D.coordinate b (c.symm t) (s i).index /
          D.coordinate b (c.symm t) p = t i := by
        filter_upwards [c.open_target.eventually_mem hcy] with t ht
        exact fun i ↦ (he _ (c.map_target ht) i).symm.trans (congrFun (c.right_inv ht) i)
      have hr := exchangeRead_lowering (F := D.flag ∘ c.symm) (c := b) (p := p) (s := s)
        (hh c y hcy hcD) ((D.hol _ hcD).comp (c.symm_regAt hcy))
        (D.hood _ hcD) (hne _ (c.map_target hcy)) hrat
      intro v w hvw
      funext i
      have h := hr i v
      rw [hvw,hr i w] at h
      exact h.symm
    have hr := (ImmersedMetric.chart_regular_iff hcy (D.hol _ hcD) (hh c y hcy hcD)).mpr
      ((ImmersedMetric.regular_iff _ (lowering_degree (D.flag ∘ c.symm) y)).mpr hι)
    rw [hdy] at hr
    exact (ImmersedMetric.regular_iff _ (lowering_degree Φ z)).mp
      ((ImmersedMetric.chart_regular_iff hz (D.hol _ hD) (hh d z hz hD)).mp hr)
  refine ⟨hi,?_⟩
  intro T _ _ j _ Δ hΔ E C t hx w a ha
  have hn := (sncn_of_dim hΔ).logCot
  have hs' := Grading.separates_of_period_squares hn hi ha
  exact ⟨hs',fun i ↦ F.chartComparison_of_generic j hn (C.surjective hs') i⟩

end SelectedFrame

end Positive.Active
end

#print axioms Positive.Active.Higgs.Grading.germScalar
#print axioms Positive.Active.Higgs.Grading.pulledDirection
#print axioms Positive.Active.Higgs.Grading.pulledDirection_basis
#print axioms Positive.Active.Higgs.Grading.pulledDirection_unique
#print axioms Positive.Active.Higgs.Grading.pulledDirection_unit
#print axioms Positive.Active.Higgs.Grading.readFibre
#print axioms Positive.Active.Higgs.Grading.readFibre_tmul
#print axioms Positive.Active.Higgs.Grading.pulledPair
#print axioms Positive.Active.Higgs.Grading.pulledPair_tmul
#print axioms Positive.Active.Higgs.Grading.pulledPair_residue
#print axioms Positive.Active.Higgs.Grading.PeriodSquare
#print axioms Positive.Active.Higgs.Grading.PeriodSquare.ker_of_null
#print axioms Positive.Active.Higgs.Grading.separates_of_period_squares
#print axioms Positive.Active.Higgs.Grading.separates_of_exchange_squares
#print axioms Positive.Active.Higgs.Grading.interiorCoframe
#print axioms Positive.Active.Higgs.Grading.interiorCoframe_apply
#print axioms Positive.Active.Higgs.Grading.pulledDirection_inclusion
#print axioms Positive.Active.Higgs.Grading.pulledPair_inclusion
#print axioms Positive.Active.Higgs.Grading.PeriodSquare.of_ordinary
#print axioms Positive.Active.SelectedFrame.exists_plucker_stalk_test
#print axioms Positive.Active.Higgs.Plucker.exchangeRead
#print axioms Positive.Active.Higgs.Plucker.exchange_derivative_lowering
#print axioms Positive.Active.Higgs.Plucker.exchangeRead_lowering
#print axioms Positive.Active.Higgs.Grading.Uses
#print axioms Positive.Active.Higgs.Grading.Uses.tangent_eq
#print axioms Positive.Active.Higgs.Grading.TensorNull
#print axioms Positive.Active.Higgs.Grading.separates_of_tensorNull
#print axioms Positive.Active.Higgs.Grading.axis
#print axioms Positive.Active.Higgs.Grading.residueValue_axes
#print axioms Positive.Active.Higgs.Grading.ExchangeAxes
#print axioms Positive.Active.Higgs.Grading.separates_of_exchange_axes
#print axioms Positive.Active.SelectedFrame.exists_plucker_tensor_test
#print axioms Positive.Active.Higgs.Plucker.graph_sub_lowering_mem
#print axioms Positive.Active.Higgs.GraphFormula.of_preimages
#print axioms Positive.Active.Higgs.exists_local_preimages
#print axioms Positive.Active.Higgs.Plucker.columnRead
#print axioms Positive.Active.Higgs.GraphFormula.ker_columnRead_le
#print axioms Positive.Active.Higgs.Plucker.exists_lowering_of_ker_columnRead_le
#print axioms Positive.Active.Higgs.graphFormula_iff_ker_columnRead_le
#print axioms Positive.Active.Higgs.Plucker.ker_columnRead_eq_bot_of_span
#print axioms Positive.Active.Higgs.graphFormula_iff_span_of_immersive
#print axioms Positive.Active.Higgs.graphFormula_iff_exchange_vanish
#print axioms Positive.Active.Higgs.graphFormula_iff_contraction_minor
#print axioms Positive.Active.Higgs.ChartComparison.of_surjective
#print axioms Positive.Active.SelectedFrame.chartComparison_of_stalk
#print axioms Positive.Active.SelectedFrame.chartComparison_of_generic
#print axioms Positive.Active.SelectedFrame.chartComparison_iff_separates
#print axioms Positive.Active.Higgs.Plucker.Block.kernelProjection
#print axioms Positive.Active.Higgs.Plucker.Block.kernelProjection_apply
#print axioms Positive.Active.Higgs.Plucker.Block.kernelProjection_fixed_iff
#print axioms Positive.Active.Higgs.Plucker.Block.kernelProjection_jet
#print axioms Positive.Active.Higgs.Plucker.Block.ker_jet_of_ray_samples
#print axioms Positive.Active.Higgs.Plucker.Block.RowSamples
#print axioms Positive.Active.Higgs.Plucker.Block.exchange_kernel_eq_zero
#print axioms Positive.Active.Higgs.big_log_of_row_samples
#print axioms Positive.Active.SelectedFrame.exists_plucker_contraction_test
#print axioms Positive.Active.Higgs.Plucker.Block.pivotRelation
#print axioms Positive.Active.Higgs.Plucker.Block.pivotRelation_mem
#print axioms Positive.Active.Higgs.Plucker.pairing_eq_exchange_sub
#print axioms Positive.Active.Higgs.Plucker.TriangularSamples
#print axioms Positive.Active.Higgs.Plucker.TriangularSamples.surjective
#print axioms Positive.Active.Higgs.Plucker.FlatLowerSamples
#print axioms Positive.Active.Higgs.Plucker.TriangularSamples.of_flat_defect
#print axioms Positive.Active.Higgs.Plucker.big_of_triangular_samples
#print axioms Positive.Active.Higgs.Plucker.exchangeJumps
#print axioms Positive.Active.Higgs.Plucker.exchangeSlot
#print axioms Positive.Active.Higgs.Plucker.exchangeJumps_card
#print axioms Positive.Active.Higgs.Plucker.exchangeProduct
#print axioms Positive.Active.Higgs.Plucker.exchangeProduct_reg
#print axioms Positive.Active.Higgs.Plucker.exchangePairing
#print axioms Positive.Active.Higgs.Plucker.exchangePairing_eq
#print axioms Positive.Active.Higgs.Plucker.big_of_exchangePairing_samples
#print axioms Positive.Active.SelectedFrame.exists_plucker_exchange_charts
#print axioms Positive.Active.SelectedFrame.exists_plucker_pairing_test
#print axioms Positive.Active.Higgs.Plucker.flagLift_apply
#print axioms Positive.Active.Higgs.Plucker.flagLift_self
#print axioms Positive.Active.Higgs.Plucker.hol_flagLift
#print axioms Positive.Active.Higgs.Plucker.flagLift_grade
#print axioms Positive.Active.Higgs.Plucker.flagLift_mem
#print axioms Positive.Active.Higgs.Plucker.flagLift_nilpotent
#print axioms Positive.Active.Higgs.Plucker.flagLift_det
#print axioms Positive.Active.Higgs.Plucker.flagLift_map
#print axioms Positive.Active.Higgs.Plucker.flagLift_carries
#print axioms Positive.Active.Higgs.Plucker.flagLift_unique
#print axioms Positive.Active.Higgs.Plucker.flagCompression_nilpotent
#print axioms Positive.Active.Higgs.Plucker.flagCompression_det
#print axioms Positive.Active.Higgs.Plucker.liftedFrame_basis
#print axioms Positive.Active.Higgs.Plucker.liftedFrame_minor
#print axioms Positive.Active.Higgs.Plucker.flagLift_marked
#print axioms Positive.Active.Higgs.Plucker.flagLift_derivative
#print axioms Positive.Active.Higgs.Plucker.liftedFrame_product
#print axioms Positive.Active.SelectedFrame.exists_common_plucker_frame

#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_pivotGerm
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.normalized
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.minor_one
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.expand
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.unique
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.eval
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.unit_iff
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.change
#print axioms Positive.Active.Higgs.Plucker.Transverse.PivotGerm.cocycle
#print axioms Positive.Active.Higgs.Plucker.Transverse.norm_le_of_weightBlocks
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_weight_independent_readout
#print axioms Positive.Active.Higgs.Plucker.Transverse.WeightedWindows.readouts
#print axioms Positive.Active.Higgs.Plucker.Transverse.WeightedWindows.eventually_finrank_le
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_annular_interpolant_of_ker
#print axioms Positive.Active.Higgs.Plucker.Transverse.WeightedWindows.annularLifts
#print axioms Positive.Active.Higgs.Plucker.Transverse.WeightedWindows.plucker
#print axioms Positive.Active.Higgs.Plucker.exists_maximal_minor
#print axioms Positive.Active.Higgs.Plucker.coord_eq_sum_exchanges
#print axioms Positive.Active.Higgs.Plucker.norm_le_pivot_of_exchanges
#print axioms Positive.Active.Higgs.Plucker.norm_le_pivot_of_close
#print axioms Positive.Active.Higgs.Plucker.exists_stable_pivot
#print axioms Positive.Active.Higgs.Plucker.exists_uniform_row_menu
#print axioms Positive.Active.Higgs.Plucker.exists_stable_block_readout
#print axioms Positive.Active.Higgs.Plucker.PeriodData.exists_bounded_chart
#print axioms Positive.Active.SelectedFrame.exists_bounded_local_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_annular_interpolant
#print axioms Positive.Active.Higgs.Plucker.Transverse.horizontal_disc_readout
#print axioms Positive.Active.Higgs.Plucker.Transverse.log_window_bound
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows.readouts
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows.eventually_finrank_le
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows.annularLifts
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows.finrank_limitSpan
#print axioms Positive.Active.Higgs.Plucker.Transverse.LogDiscWindows.exists_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.logDiscWindows_of_bounded_gauges
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_plucker_of_analytic_span
#print axioms Positive.Active.Higgs.Plucker.Transverse.limitSpan_le_of_gap
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_le_of_approx
#print axioms Positive.Active.Higgs.Plucker.Transverse.limitSpan_radial
#print axioms Positive.Active.Higgs.Plucker.Transverse.uniform_inverse_of_circles
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_circle_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.Angular.midcircle_bound
#print axioms Positive.Active.Higgs.Plucker.Transverse.AnnularLifts.minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.annularLifts_of_limitSpan
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_iff_annularLifts
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_iff_minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.CircleOscillation.minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.uniform_inverse_of_minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.germs_of_minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_of_minimum
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_minimum_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.uniform_inverse_of_oscillation
#print axioms Positive.Active.Higgs.Plucker.Transverse.germs_of_oscillation
#print axioms Positive.Active.Higgs.Plucker.Transverse.finrank_limitSpan_of_oscillation
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_oscillation_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.sampledAxes_of_slice_limitSpan
#print axioms Positive.Active.Higgs.Plucker.Transverse.uniform_inverse_of_samples
#print axioms Positive.Active.Higgs.Plucker.Transverse.axisLittleO_of_samples
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_sampled_plucker
#print axioms Positive.Active.Higgs.Plucker.RadialSamples.determines
#print axioms Positive.Active.Higgs.Plucker.Block.dense_ker_of_determines
#print axioms Positive.Active.SelectedFrame.dense_ker_of_chart_samples
#print axioms Positive.Active.SelectedFrame.exists_plucker_pivot_of_radial_samples
#print axioms Positive.Active.Higgs.Plucker.Transverse.HasColumns.interpolate
#print axioms Positive.Active.Higgs.Plucker.Transverse.punctured_readout
#print axioms Positive.Active.Higgs.Plucker.Transverse.bounded_of_axis_littleO
#print axioms Positive.Active.Higgs.Plucker.Transverse.axisLittleO_of_slice_limitSpan
#print axioms Positive.Active.Higgs.Plucker.Transverse.uniform_inverse_of_axis_littleO
#print axioms Positive.Active.Higgs.Plucker.Transverse.germs_of_axis_littleO
#print axioms Positive.Active.Higgs.Plucker.Transverse.exists_axis_plucker
#print axioms Positive.Active.Higgs.Plucker.Transverse.extend_readout
#print axioms Positive.Active.Higgs.Plucker.Transverse.germs_of_subpole
#print axioms Positive.Active.Higgs.Plucker.Transverse.germs_of_limitSpan
#print axioms Positive.Active.SelectedFrame.Restriction.hasColumns_of_marked_branch
#print axioms Positive.Active.Higgs.Plucker.graphEquiv
#print axioms Positive.Active.Higgs.Plucker.graphFrame_basis
#print axioms Positive.Active.Higgs.Plucker.pivotFrame_eval
#print axioms Positive.Active.Higgs.Plucker.smooth_pluckerWeight
#print axioms Positive.Active.Higgs.Plucker.hessian_of_levi_limit
#print axioms Positive.Active.Higgs.Plucker.chernEval_of_levi_limit
#print axioms Positive.Active.Higgs.Plucker.chernTwo_apply
#print axioms Positive.Active.Higgs.Plucker.chernTwo_pullback
#print axioms Positive.Active.Higgs.Plucker.RealizesProbe.big_log
#print axioms Positive.Active.Higgs.Plucker.stepGramRatio_limit
#print axioms Positive.Active.Higgs.Plucker.graphPotential_limit
#print axioms Positive.Active.Higgs.Plucker.graphPotential_positive_iff
#print axioms Positive.Active.SelectedFrame.exists_positive_plucker_frame
#print axioms Positive.Active.SelectedFrame.exists_periodData
#print axioms Positive.Active.SelectedFrame.exists_local_step_frames
#print axioms Positive.Active.SelectedFrame.exists_local_plucker
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.levi_pullback
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.levi_zero_iff_exchange
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.levi_regular_open_dense
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.metric_levi_limit
#print axioms Positive.Active.Higgs.Plucker.Block.liesIn_iff_factor_graphRead
#print axioms Positive.Active.Higgs.Plucker.System.eval_graph_iff_ker_le
#print axioms Positive.Active.Higgs.Plucker.System.eval_graph_iff_graphRel
#print axioms Positive.Active.SelectedFrame.exists_split_local_plucker
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.metric_disc_compare
#print axioms Positive.Active.SelectedFrame.GriffithsPatch.metric_punctured_compare
#print axioms Positive.Active.Higgs.Plucker.exists_unique_horizontal_extension
#print axioms Positive.Active.SelectedFrame.Sheet.exists_punctured_periodData
#print axioms Positive.Active.SelectedFrame.Restriction.exists_meridian_plucker
#print axioms Positive.Active.Higgs.Plucker.extend_hyperplanes
#print axioms Positive.Active.SelectedFrame.Restriction.markedProduct_iff_axes
#print axioms Positive.Active.SelectedFrame.Restriction.markedProduct_iff_monodromy
#print axioms Positive.Active.SelectedFrame.Restriction.exists_axes_plucker
#print axioms Positive.Active.PolyDisc.exists_normal_plot
#print axioms Positive.Active.PolyDisc.lift_ball
#print axioms Positive.Active.SelectedFrame.Restriction.hasBallPlucker_of_extension
#print axioms Positive.Active.SelectedFrame.Restriction.resolved_extension_iff
#print axioms Positive.Active.SelectedFrame.Restriction.exists_resolved_plucker
#print axioms Positive.Active.PolyDisc.lift_tangential
#print axioms Positive.Active.PolyDisc.rebase_lifts
#print axioms Positive.Active.PolyDisc.exists_crossingChart
#print axioms Positive.Active.PolyDisc.CrossingChart.extend_flag
#print axioms Positive.Active.SelectedFrame.Restriction.crossing_lifts_iff
#print axioms Positive.Active.SelectedFrame.Restriction.markedPatch_of_lift
#print axioms Positive.Active.SelectedFrame.Restriction.MarkedPatch.unique
#print axioms Positive.Active.SelectedFrame.Restriction.neighbourhood_markings_iff
#print axioms Positive.Active.SelectedFrame.Restriction.exists_neighbourhood_plucker
#print axioms Positive.Active.SelectedFrame.Restriction.neighbourhood_plucker_iff
#print axioms Positive.Active.Higgs.Plucker.frameProduct_eval_iff_span
#print axioms Positive.Active.Higgs.Plucker.frameProduct_ratios_of_span
#print axioms Positive.Active.SelectedFrame.exists_plucker_descent_through
#print axioms Positive.Active.Higgs.Plucker.Block.uniqueDiff_of_basis_samples
#print axioms Positive.Active.Higgs.Plucker.Block.jet_eq_of_samples
#print axioms Positive.Active.Higgs.Plucker.Block.graph_jet_of_section_samples
#print axioms Positive.Active.Higgs.Plucker.Block.graph_jet_of_kernel_samples
#print axioms Positive.Active.Higgs.Plucker.Block.graph_jet_of_kernel_germ
#print axioms Positive.Active.Higgs.big_log_of_kernel_samples
#print axioms Positive.Active.Higgs.big_log_of_kernel_basis_samples
#print axioms Positive.Active.Higgs.big_log_of_kernel_germs
#print axioms Positive.Active.Higgs.Plucker.differentiable_frameProduct
#print axioms Positive.Active.Higgs.Plucker.frameProduct_projection_jet
#print axioms Positive.Active.Higgs.Plucker.frameProduct_jet_of_row_samples
#print axioms Positive.Active.SelectedFrame.exists_plucker_jet_through
#print axioms Positive.Active.SelectedFrame.exists_horizontal_periodData_through
#print axioms Positive.Active.SelectedFrame.exists_local_pivotFrame
#print axioms Positive.Active.SelectedFrame.exists_plucker_eval_ratios
#print axioms Positive.Active.SelectedFrame.exists_plucker_pivot_of_dense_ker
#print axioms Positive.Active.SelectedFrame.big_of_plucker_dense_ker

namespace Positive.Active.SelectedFrame.Restriction.ResolvedPluckerChart
#print axioms through
#print axioms covers
#print axioms realChange_comp
#print axioms change_germ
#print axioms change_comp
#print axioms preserves
#print axioms hol_detProduct
#print axioms detProduct_ne
#print axioms detProduct_comp
#print axioms hol_factor
#print axioms factor_comp
#print axioms metric_glue
#print axioms hol_jumpFactor
#print axioms jumpFactor_ne
#print axioms jumpFactor_comp
#print axioms reindex_comp
#print axioms coordinate_glue
#print axioms ratio_glue
#print axioms levi_glue
#print axioms levi_semipositive
#print axioms levi_zero_iff_exchange
#print axioms metric_levi_limit
#print axioms open_regular
#print axioms intrinsic_flat
#print axioms regular_of_flat
#print axioms dense_regular
#print axioms exists_detecting_pivot
#print axioms smooth_metric
#print axioms smooth_curvature
#print axioms curvature_closed
#print axioms chernEval_eq
#print axioms curvature_eval
#print axioms curvature_glue
#print axioms curvature_change
#print axioms curvature_semipositive
#print axioms curvature_zero_iff_exchange
#print axioms curvature_positive_open_dense
end Positive.Active.SelectedFrame.Restriction.ResolvedPluckerChart
