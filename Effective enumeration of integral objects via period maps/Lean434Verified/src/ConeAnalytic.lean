import ConeFibre
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# The analytified cone quotient and its vertex in §7

Use the relative analytification of the spectrum of the arithmetic invariant
ring after extension to `ℂ`. The parameter on the vertex is `s` itself. Its
map into the quotient comes from the surjection onto the Laurent ring.
The target of the period map is the unordered product period quotient.
-/

noncomputable section

namespace Q478.Cone.QuotientModel.ComplexFibre

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Twelve.LegendreProduct Q478.Twelve.LegendreProduct.Cone
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000

abbrev D := ℂ ⊗[sixthRing] QuotientRing
abbrev XAn := (Sp.map (B := D) (algebraMap ℂ D)).An (Sp.pt (RingHom.id ℂ))
abbrev VertexAn := (Sp.map (algebraMap ℂ (LaurentPolynomial ℂ))).An (Sp.pt (RingHom.id ℂ))

private def algPoints (R : Type) [CommRing R] [Algebra ℂ R] :
    (Sp.map (algebraMap ℂ R)).An (Sp.pt (RingHom.id ℂ)) ≃ (R →ₐ[ℂ] ℂ) where
  toFun x := { x.val.toRingHom with
    commutes' := by
      intro r
      have h : (Sp.map (algebraMap ℂ R)).pt x.val = Sp.pt (RingHom.id ℂ) := x.property
      rw [Sp.map_pt] at h
      exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective h) r }
  invFun f := ⟨Sp.pt f.toRingHom, by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun r => f.commutes r)⟩
  left_inv x := Subtype.ext (Sp.pt_toRingHom x.val)
  right_inv f := AlgHom.ext fun r => DFunLike.congr_fun (Sp.toRingHom_pt f.toRingHom) r

def pointEquiv : XAn ≃ Point := algPoints D

def coordEquiv : XAn ≃ X := pointEquiv.trans pointsEquiv

theorem coordEquiv_val (x : XAn) : (coordEquiv x).val = coordinates (pointEquiv x) := rfl

theorem hol_coordEquiv (x : XAn) : RegAt .hol coordEquiv x := by
  have h (r : QuotientRing) :
      RegAt .hol (fun q : XAn => pointEquiv q (1 ⊗ₜ[sixthRing] r)) x :=
    (Sp.regAt_toRingHom_apply x.val ((1 : ℂ) ⊗ₜ[sixthRing] r)).comp regAt_subtype_val
  exact regAt_subtype.mpr (((h sCoord).prodMk ((h aCoord).prodMk (h bCoord))).prodMk
    ((h cdCoord).prodMk ((h tcCoord).prodMk (h tdCoord))))

/-! ## Restriction of the six invariant functions to the closed vertex -/

def vertexInclusion : Sp (LaurentPolynomial ℂ) ⟶ Sp D := Sp.map (fibreVertexMap ℂ).toRingHom

theorem vertex_closed : IsClosedImmersion vertexInclusion :=
  IsClosedImmersion.spec_of_surjective _ (fibreVertexMap_surjective ℂ)

theorem vertex_over : vertexInclusion ≫ Sp.map (B := D) (algebraMap ℂ D) =
    Sp.map (algebraMap ℂ (LaurentPolynomial ℂ)) := by
  rw [vertexInclusion, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun z => (fibreVertexMap ℂ).commutes z)

def includeVertex : VertexAn → XAn := vertexInclusion.an vertex_over

theorem hol_includeVertex (p : VertexAn) : RegAt .hol includeVertex p :=
  vertexInclusion.regAt_an vertex_over p

theorem includeVertex_eval (p : VertexAn) (r : D) :
    pointEquiv (includeVertex p) r = p.val.toRingHom (fibreVertexMap ℂ r) := by
  change ((Sp.map (fibreVertexMap ℂ).toRingHom).pt p.val).toRingHom r = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

private theorem vanishes (p : VertexAn) (r : QuotientRing) (h : vertexMap r = 0) :
    pointEquiv (includeVertex p) (1 ⊗ₜ[sixthRing] r) = 0 := by
  rw [includeVertex_eval, fibreVertexMap_tmul, h, TensorProduct.tmul_zero, map_zero, map_zero]

theorem vertex_coords (p : VertexAn) :
    (coordEquiv (includeVertex p)).val = vertex (p.val.toRingHom s) := by
  rw [coordEquiv_val, coordinates, vertex]
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_, vanishes p aCoord ?_, vanishes p bCoord ?_⟩, vanishes p cdCoord ?_,
    vanishes p tcCoord ?_, vanishes p tdCoord ?_⟩
  · rw [includeVertex_eval, fibreVertexMap_s]
  all_goals
    change (toVertex parameter vertex_denom_unit _).re = 0
    simp [aCoord, bCoord, cdCoord, tcCoord, tdCoord, vertexCoords]

/-! ## Laurent evaluations on analytic plots -/

private theorem hol_laurent {T : Type} [TopologicalSpace T] [Plots T] (p : T)
    (g : T → LaurentPolynomial ℂ →+* ℂ)
    (hc : ∀ x a, g x (LaurentPolynomial.C a) = a)
    (hs : RegAt .hol (fun x => g x s) p) (r : LaurentPolynomial ℂ) :
    RegAt .hol (fun x => g x r) p := by
  have h (q : Polynomial ℂ) : RegAt .hol (fun x => g x q.toLaurent) p := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, hc]
      exact regAt_const.mul (hs.pow n)
  obtain ⟨⟨a,b⟩, e⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial ℂ)) r
  have hu (x : T) := ((IsLocalization.map_units (LaurentPolynomial ℂ) b).map (g x)).ne_zero
  refine ((h a).div (h b.val) (hu p)).congr (Eventually.of_forall fun x => ?_)
  apply (div_eq_iff (hu x)).mpr
  exact (congrArg (g x) e).symm.trans (map_mul _ _ _)

/-- Laurent evaluation where `z ≠ 0`, with a total extension for taking germs. -/
def vertexParam (z : ℂ) : VertexAn :=
  let u : ℂˣ := if h : z = 0 then 1 else Units.mk0 z h
  (algPoints (LaurentPolynomial ℂ)).symm
    { LaurentPolynomial.eval₂ (RingHom.id ℂ) u with
      commutes' := fun a => LaurentPolynomial.eval₂_C (RingHom.id ℂ) u a }

theorem vertexParam_s {z : ℂ} (hz : z ≠ 0) : (vertexParam z).val.toRingHom s = z := by
  let u : ℂˣ := if h : z = 0 then 1 else Units.mk0 z h
  change (Sp.pt (LaurentPolynomial.eval₂ (RingHom.id ℂ) u)).toRingHom
    (LaurentPolynomial.T 1) = z
  rw [Sp.toRingHom_pt, LaurentPolynomial.eval₂_T, zpow_one]
  simp only [u, dite_eq_right hz, Units.val_mk0]

theorem hol_vertexParam {z : ℂ} (hz : z ≠ 0) : RegAt .hol vertexParam z := by
  rw [regAt_subtype, Sp.regAt_point_iff, regAt_pi']
  filter_upwards [continuousAt_id.eventually_ne hz] with q hq
  refine hol_laurent q (fun x => (vertexParam x).val.toRingHom) ?_ ?_
  · exact fun x a => (algPoints (LaurentPolynomial ℂ) (vertexParam x)).commutes a
  · apply regAt_id.congr
    filter_upwards [continuousAt_id.eventually_ne (show q ≠ 0 from hq)] with x hx
    exact (vertexParam_s hx).symm

/-! ## The period and the intrinsic lifting obstruction -/

def periodAn : XAn → Target 3 := period ∘ pointEquiv

theorem continuous_coordEquiv : Continuous (coordEquiv : XAn → X) :=
  continuous_iff_continuousAt.mpr fun x => (hol_coordEquiv x).continuousAt

theorem continuous_periodAn : Continuous periodAn := by
  have h := continuous_period.domRestrict.comp continuous_coordEquiv
  exact h

theorem finite_periodAn (q : Target 3) : {p : XAn | periodAn p = q}.Finite :=
  (period_finite_fibres q).preimage pointEquiv.injective.injOn

theorem period_vertex (p : VertexAn) : periodAn (includeVertex p) =
    coarse ![branchJ (p.val.toRingHom s), legendreJ 3, legendreJ 4] := by
  change periodMap (coordEquiv (includeVertex p)).val = _
  rw [vertex_coords]
  simp only [periodMap, vertex, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]

/-- A germ on a plot space. The entries need only be holomorphic on that space. -/
def HasLift {T : Type} [TopologicalSpace T] [Plots T] (f : T → Target 3) (x : T) : Prop :=
  ∃ l : T → Domain 3, (∀ i, RegAt .hol (fun y => (l y i : ℂ)) x) ∧
    ∀ᶠ y in 𝓝 x, f y = project (l y)

/-- Already the pullback to the analytified algebraic vertex has no lift. -/
theorem no_vertex_lift : ¬ HasLift (periodAn ∘ includeVertex) (vertexParam (1/4)) := by
  rintro ⟨l, ha, he⟩
  have hd := hol_vertexParam (show (1/4 : ℂ) ≠ 0 by norm_num)
  apply no_disc_lift (f := (periodAn ∘ includeVertex) ∘ vertexParam) 0
  · filter_upwards [continuousAt_id.eventually_ne (show (1/4 : ℂ) ≠ 0 by norm_num)] with z hz
    rw [Function.comp_apply, Function.comp_apply, period_vertex, vertexParam_s (show z ≠ 0 from hz)]
    exact ⟨_, rfl, rfl⟩
  · refine ⟨l ∘ vertexParam, fun i => ((ha i).comp hd).analyticAt, ?_⟩
    filter_upwards [hd.continuousAt.eventually he] with z hz _
    exact hz

def branchPoint : XAn := includeVertex (vertexParam (1/4))

theorem branch_coords : (coordEquiv branchPoint).val = vertex (1/4) := by
  rw [branchPoint, vertex_coords, vertexParam_s (by norm_num : (1/4 : ℂ) ≠ 0)]

/-- No local lift even for the intrinsic analytic plots on the affine quotient. -/
theorem no_branch_lift : ¬ HasLift periodAn branchPoint := by
  rintro ⟨l, ha, he⟩
  have h := hol_includeVertex (vertexParam (1/4))
  exact no_vertex_lift ⟨l ∘ includeVertex, fun i => (ha i).comp h, h.continuousAt.eventually he⟩

end Q478.Cone.QuotientModel.ComplexFibre

end
