import PositiveWordEnumerate
import OutputQuotient
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# The arithmetic fibre of the positive-dimensional search

`Valid` fixes the base of every *coordinate* in a node.  `node_over` recovers
this equality on the whole reduced node.  Independently, `path_over` works
from an equality on the initial node and just the inclusions in `Branch`.
The last part keeps this information through the complex period step and
returns the full generic enumeration via `can_single_enumeration`.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct

namespace Positive.PlaceFiber
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 4200
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section Transport
variable {S : Scheme.{0}} {D : Atlas S} {Z : SchFT qbar} {a : Z.X ⟶ D.U}
  {b : Sp qbar ⟶ S}

/-- The chosen place pulls back along the actual cartesian arrow of `PeriodStep`. -/
theorem complex_over (h : Z.π ≫ b = a ≫ D.p) :
    let c := Sp.map (algebraMap qbar ℂ)
    (Z.baseChange c).π ≫ c ≫ b = ((Z.cart c).hom ≫ a) ≫ D.p := by
  intro c
  rw [← Category.assoc, ← (Z.cart c).pb.w, Category.assoc, h, Category.assoc]

/-- Identify the composite with the originally chosen inclusion of the number field. -/
theorem complex_joint (K : IntermediateField ℚ ℂ) [NumberField K] :
    Sp.map (algebraMap qbar ℂ) ≫ jointBase K = affineMap K ℂ := by
  unfold Sp.map jointBase jointMap affineMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext
  rfl

end Transport

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Sp K ⟶ (placeOpen K s).toScheme)

section Nodes
variable {u v : Eqns k} {Z : SchFT qbar} {ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U)}
  {β : Sp qbar ⟶ (placeOpen K s).toScheme}

/-- Only the coordinate points that actually occur on this model are needed. -/
theorem node_over_of_points [AlgebraicGeometry.IsReduced Z.X]
    (hc : ι ≫ scalarProjection U = Z.π) (hn : NodeImage T ι u)
    (hp : ∀ y : Sp qbar ⟶ D.U, coordinates T y ∈ points u → y ≫ D.p = β) :
    Z.π ≫ β = (ι ≫ chartProjection T) ≫ D.p := by
  apply (cancel_mono (placeOpen K s).ι).mp
  apply Scheme.Hom.ext_geom (terminal.from (Sp (𝓞 K))) (terminal.hom_ext ..)
    Z.π (K := qbar) ⟨𝟙 _⟩
  rintro ⟨z,hz⟩
  have hz' : z.hom ≫ Z.π = 𝟙 _ := congrArg Scheme.pt.hom hz
  have he := chartPoint_inverse T (z.hom ≫ ι) (by rw [Category.assoc,hc,hz'])
  have hy := hp _ ((hn _).mpr ⟨z.hom,he.symm⟩)
  apply Scheme.pt.ext
  change z.hom ≫ (Z.π ≫ β) ≫ _ = z.hom ≫ ((ι ≫ chartProjection T) ≫ D.p) ≫ _
  simpa only [← Category.assoc, hz', Category.id_comp] using
    congrArg (fun l => l ≫ (placeOpen K s).ι) hy.symm

/-- The invariant of the original recursion is already enough at *every* valid node. -/
theorem node_over [AlgebraicGeometry.IsReduced Z.X]
    (hc : ι ≫ scalarProjection U = Z.π) (hn : NodeImage T ι u) (hu : Valid T b u) :
    Z.π ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p := by
  apply node_over_of_points T hc hn
  intro y hy
  obtain ⟨x,hx,e⟩ := hu.1 _ hy
  exact coordinates_injective T e ▸ hx

omit [NumberField K] in
/-- An arbitrary finite sequence of core, Galois and geometric cuts stays inside its root. -/
theorem path_subset {rel : Fin w → ZeroJoin.Code} {src : Fin k → ZeroJoin.Code}
    {geo : Eqns k → Eqns k → Prop} (h : Relation.ReflTransGen (Branch K d rel src geo) u v) :
    points v ⊆ points u := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ step ih => exact step.1.1.trans ih

/-- Transport the initial scheme equality through the search.  Intermediate nodes
need no validity certificates or chosen scheme models. -/
theorem path_over {Z₀ : SchFT qbar} {ι₀ : Z₀.X ⟶ Sp (qbar ⊗[ℤ] U)}
    (hc₀ : ι₀ ≫ scalarProjection U = Z₀.π) (hn₀ : NodeImage T ι₀ u)
    (h₀ : Z₀.π ≫ β = (ι₀ ≫ chartProjection T) ≫ D.p)
    {rel : Fin w → ZeroJoin.Code} {src : Fin k → ZeroJoin.Code}
    {geo : Eqns k → Eqns k → Prop} (h : Relation.ReflTransGen (Branch K d rel src geo) u v)
    [AlgebraicGeometry.IsReduced Z.X] (hc : ι ≫ scalarProjection U = Z.π)
    (hn : NodeImage T ι v) :
    Z.π ≫ β = (ι ≫ chartProjection T) ≫ D.p := by
  apply node_over_of_points T hc hn
  intro y hy
  obtain ⟨z,hz⟩ := (hn₀ y).mp (path_subset h hy)
  have he := congrArg (fun l => z ≫ l) h₀
  rw [← hc₀] at he
  simpa only [← Category.assoc, hz, chartPoint_scalar, chartPoint_proj, Category.id_comp] using he.symm

end Nodes

/-- The original input already forces both fibre equalities along every branch path,
including the empty path. No soundness hypothesis on the geometric test is needed here. -/
theorem start_path_over [Algebra (𝓞 K) U] {m : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m)) (he : Q.val = T.l)
    (hi : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    {rel : Fin w → ZeroJoin.Code} {src : Fin k → ZeroJoin.Code}
    {geo : Eqns k → Eqns k → Prop} {v : Eqns k}
    (h : Relation.ReflTransGen (Branch K d rel src geo) (startEqns Q) v)
    {Z : SchFT qbar} [AlgebraicGeometry.IsReduced Z.X] {ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U)}
    (hc : ι ≫ scalarProjection U = Z.π) (hn : NodeImage T ι v) :
    let c := Sp.map (algebraMap qbar ℂ)
    Z.π ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p ∧
    (Z.baseChange c).π ≫ affineMap K ℂ ≫ b =
      ((Z.cart c).hom ≫ ι ≫ chartProjection T) ≫ D.p := by
  have hu := start_valid T b hi hb Q he
  have H : Z.π ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p := by
    apply node_over_of_points T hc hn
    intro y hy
    obtain ⟨x,hx,e⟩ := hu.1 _ (path_subset h hy)
    exact coordinates_injective T e ▸ hx
  refine ⟨H,?_⟩
  rw [← complex_joint K, Category.assoc]
  exact complex_over (D := D) H

section Fixed
variable {S : Scheme.{0}} {R : Atlas S} {β : Sp qbar ⟶ S} {σ : Sp ℂ ⟶ S}

/-- All subsequent maps over the complex numbers, in particular normalization
and restriction to an open, preserve the selected complex fibre. -/
theorem precomp_over {W N : SchFT ℂ} {a : W.X ⟶ R.U}
    (h : W.π ≫ σ = a ≫ R.p) (p : N ⟶ W) : N.π ≫ σ = (p.hom ≫ a) ≫ R.p := by
  rw [← p.over, Category.assoc, h, Category.assoc]

/-- `PeriodStep` restricted to the arithmetic fibre. -/
def PeriodStepAt (R : Atlas S) (β : Sp qbar ⟶ S) : Prop :=
  ∀ (Z : SchFT qbar) (a : Z.X ⟶ R.U), Z.π ≫ β = a ≫ R.p →
    let c := Sp.map (algebraMap qbar ℂ)
    let W := Z.baseChange c
    AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
    HasAction R ((Z.cart c).hom ≫ a) W.π →
    IsClosedImmersion (prod.lift W.π ((Z.cart c).hom ≫ a)) →
    ComplexNode (D := R) Z a

/-- Common hypotheses for the normalization criteria, only on one complex fibre.
The conclusion can be specialized to a cover or to an upstream geometric criterion. -/
def StepAt (R : Atlas S) (σ : Sp ℂ ⟶ S)
    (P : ∀ W N : SchFT ℂ, (N ⟶ W) → (W.X ⟶ R.U) → W.X.Opens → Prop) : Prop :=
  ∀ (W : SchFT ℂ) (a : W.X ⟶ R.U), W.π ≫ σ = a ≫ R.p →
    AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
    HasAction R a W.π → IsClosedImmersion (prod.lift W.π a) →
    ∀ (V : W.X.Opens) [QuasiCompact V.ι] [IsFinite V.ι.fromNormalization],
    V = W.π.smoothLocus → IsDominant V.ι → Smooth (V.ι ≫ W.π) →
    HasAction R (V.ι ≫ a) (V.ι ≫ W.π) → nnNormal V.ι.normalization →
    (∃ h : pullback R.t (V.ι.fromNormalization ≫ a) ⟶ V.ι.normalization, Etale h ∧
      h ≫ V.ι.fromNormalization ≫ W.π =
        pullback.snd R.t (V.ι.fromNormalization ≫ a) ≫ V.ι.fromNormalization ≫ W.π ∧
      h ≫ V.ι.fromNormalization ≫ a = pullback.fst R.t (V.ι.fromNormalization ≫ a) ≫ R.s) →
    P W _ (normMap W V) a V

abbrev NormalStepAt (R : Atlas S) (σ : Sp ℂ ⟶ S) : Prop :=
  StepAt R σ (CoverOnNormal (D := R))

theorem StepAt.map {P Q : ∀ W N : SchFT ℂ, (N ⟶ W) → (W.X ⟶ R.U) → W.X.Opens → Prop}
    (step : StepAt R σ P)
    (f : ∀ W N p a V, W.π ≫ σ = a ≫ R.p → P W N p a V → Q W N p a V) : StepAt R σ Q := by
  intro W a hw hred hd hx hc V hq hf hu hi hs hy hn he
  exact f W _ _ a V hw (step W a hw hred hd hx hc V hu hi hs hy hn he)

/-- Keep the base equality when passing from the arithmetic node to the normal step. -/
theorem period_of_normal (step : NormalStepAt R (Sp.map (algebraMap qbar ℂ) ≫ β)) :
    PeriodStepAt R β := by
  intro Z a hz c W hred hd hx hc
  let t := (Z.cart c).hom ≫ a
  obtain ⟨V,hu,hi,hs,hq⟩ := smooth_open_data W
  have hf := nf_fromNormalization V.ι W.π
  have hy : HasAction R (V.ι ≫ t) (V.ι ≫ W.π) := by
    obtain ⟨h,he,hπ,ha⟩ := action_etale (D := R) hx
    rw [hu]
    exact action_smooth (D := R) h hπ ha
  apply complex_of_norm (D := R) Z a V
  exact step W t (complex_over (D := R) hz) hred hd hx hc V hu hi hs hy
    (nn_normalization W.π V.ι) (norm_action_etale (D := R) t W.π V.ι hx hy)

end Fixed

/-- Same algebraic covers as `CoversAlgebraic`, required only on subschemes in the
arithmetic fibre. `b` is the original generic point, as in `Valid T b`. -/
def CoversAlgebraicAt : Prop :=
  ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z],
    (ι ≫ scalarProjection U) ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p →
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    AlgebraicCover T ι

/-- Apply the period argument to this model only, retaining its base equality. -/
theorem complex_of_period (step : PeriodStepAt D (jointBase K ≫ b))
    (Z : SchFT qbar) (ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z.X] (hc : ι ≫ scalarProjection U = Z.π)
    (hz : Z.π ≫ jointBase K ≫ b = (ι ≫ chartProjection T) ≫ D.p)
    (hi : Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _})
    (hs : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) :
    ComplexNode (D := D) Z (ι ≫ chartProjection T) := by
  let u := Sp.map (algebraMap qbar ℂ)
  have hu : Surjective (Z.cart u).hom := MorphismProperty.of_isPullback
    (Z.cart u).pb.flip (by unfold u; infer_instance)
  exact step Z (ι ≫ chartProjection T) hz (reduced_complex Z)
    (infinite_dimension_complex Z hi (Z.baseChange u) (Z.cart u).hom)
    (complex_action (D := D) Z _ (node_action T Z ι hc hs))
    (MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_prodLift_of_isPullback (Z.cart u).pb _) (chart_product_closed T Z ι hc))

section Search
variable [Algebra (𝓞 K) U] {m : ℕ} (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m))

include Q in
theorem algebraic_of_period (step : PeriodStepAt D (jointBase K ≫ b)) :
    CoversAlgebraicAt T b := by
  intro Z ι hι hred hz hi hs
  have := chart_lft T
  have := chart_qc T
  have := chart_qs T
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (tensor_finite Q))
  have : IsSFT (ι ≫ scalarProjection U) := by exact {}
  let R : SchFT qbar := ⟨Z,ι ≫ scalarProjection U⟩
  have hr := complex_of_period T b step R ι rfl hz hi hs
  obtain ⟨L,V,N,W,j,hj,q,hq,he,p,hp,O,hO,hsm,hpr,hgi,hw,g,hg,ho,hd,hb,hbase,ha⟩ :=
    specialize_complex (D := D) R (ι ≫ chartProjection T) hr
  have haff : IsAffine Z := isAffine_of_isAffineHom ι
  have hn : IsAffine N.X := isAffine_of_isAffineHom p.hom
  have hv : IsAffine V.X := isAffine_of_isAffineHom q.hom
  let a := (j ≫ q.hom ≫ p.hom) ≫ ι ≫ chartProjection T
  obtain ⟨h,hg',ha'⟩ := ha
  have ec : g ≫ W.π = (j ≫ q.hom ≫ p.hom ≫ ι) ≫ scalarProjection U := by
    rw [hbase]
    change (j ≫ q.hom ≫ p.hom) ≫ ι ≫ scalarProjection U = _
    simp only [Category.assoc]
  refine ⟨L,V.X,N.X,hv,hn,j,hj,q.hom,hq,he,p.hom,hp,O,hO,ho,W,hsm,hpr,hgi,hw,
    g,hg,a,h,hd,hb,ec,?_,ha',?_,hg'⟩
  · unfold a
    simp only [Category.assoc]
  · rw [← ec,← Category.assoc,hg',Category.assoc]

include Q in
/-- Interface to a normal-step criterion at the specified inclusion `K ↪ ℂ`. -/
theorem algebraic_of_normal (step : NormalStepAt D (affineMap K ℂ ≫ b)) :
    CoversAlgebraicAt T b := by
  apply algebraic_of_period T b Q
  apply period_of_normal
  rwa [← Category.assoc, complex_joint]

omit [NumberField K] [GroupoidLaws D] [Algebra (𝓞 K) U] in
/-- The descent of the projective target is pointwise in the model. -/
private theorem descend_cover {Z : Scheme.{0}} {ι : Z ⟶ Sp (qbar ⊗[ℤ] U)}
    (hc : AlgebraicCover T ι) : GeometricCover T ι := by
  obtain ⟨X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,W,hs,hpr,hgi,hint,g,hdom,a,h,
    hd,hbig,hbase,ha,ha',hπ,hg⟩ := hc
  obtain ⟨F,hF,Y,hsm,hprop,hgY,hY,e,b,hb,sq,hdy,hby⟩ := descend_target W hd hbig
  refine ⟨F,hF,X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,Y.X,Y.π,hprop,hsm,hY,hgY,e,
    g ≫ b,inferInstance,a,h,hdy,hby,?_,ha,ha',hπ,?_⟩
  · rw [Category.assoc,sq.w,← Category.assoc,hbase]
  · rw [← Category.assoc,hg,Category.assoc]

include Q in
/-- The point at which `single_of_reduced` used to forget `hu`. Discharge the
extra base equality before asking for a cover, still using the original `node_scheme`. -/
theorem single_of_algebraic (cover : CoversAlgebraicAt T b) {u : Eqns k}
    (hu : Valid T b u) (hs : Saturated T u) (hi : (points u).Infinite) : SingleTargetNode T u := by
  obtain ⟨Z,ι,hι,hred,hn⟩ := node_scheme T u
  have sat : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x :=
    fun x y hxy hy => (hn x).mp (hs x y hxy ((hn y).mpr hy))
  have := tensor_noetherian Q
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (tensor_finite Q))
  have : IsSFT (ι ≫ scalarProjection U) := by exact {}
  let R : SchFT qbar := ⟨Z,ι ≫ scalarProjection U⟩
  have hz := node_over T b (Z := R) (ι := ι) rfl hn hu
  have hcover := cover Z ι hz (node_infinite T b ι hu hi hn) sat
  obtain ⟨F,hF,X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,Y,ρ,hy,hs',hi',hg,e,g,
    hd,a,h,hdim,hbig,hbase,ha,ha',hπ,hg'⟩ := descend_cover T hcover
  refine ⟨F,hF,X,V,N,Z,noetherian_of_open_finite j (q ≫ p ≫ ι),hV,hN,
    (j ≫ q ≫ p ≫ ι) ≫ scalarProjection U,inferInstance,j,hj,q ≫ p ≫ ι,inferInstance,
    q,hq,het,p,ι,hι,O,hO,rfl,hr,rfl,hn,Y,ρ,hy,hs',hi',hg,e,g,hd,a,h,hdim,
    hasSection_of_big e hbig,hbase,ha,ha',hπ,hg'⟩

end Search

open Positive.Output

/-- Arithmetic search with the same generic output contract as
`Positive.Output.can_enumerate_generic`, using only fixed-fibre algebraic covers. -/
theorem can_enumerate_algebraic :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : CoversAlgebraicAt T b),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            GenericExact b L)
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_single_enumeration
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_obtain a z m g L h (hc) := run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he
    (fun _ hu hsat _ hinf => single_of_algebraic T b Q progress hu hsat hinf)
  all_goals try eff
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_apply hc
  exact ⟨h.1, h.2, (exact_of_complete g hb h.1 h.2).generic hb⟩

/-- Drop-in input order and generic output for the geometric step at one place. -/
theorem can_enumerate_generic :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : NormalStepAt D (affineMap K ℂ ≫ b)),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            GenericExact b L)
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_algebraic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ step
  eff_apply run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he
    (algebraic_of_normal T b Q step)
  all_goals eff

end
end Positive.PlaceFiber

#print axioms Positive.PlaceFiber.node_over
#print axioms Positive.PlaceFiber.path_over
#print axioms Positive.PlaceFiber.start_path_over
#print axioms Positive.PlaceFiber.algebraic_of_normal
#print axioms Positive.PlaceFiber.single_of_algebraic
#print axioms Positive.PlaceFiber.can_enumerate_algebraic
#print axioms Positive.PlaceFiber.can_enumerate_generic
