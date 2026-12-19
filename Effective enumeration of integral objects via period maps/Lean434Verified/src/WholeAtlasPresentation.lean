import WholeAtlasReduction
import WholeLiftEnumeration

/-!
# Definition 1.1 with two explicit projections

Use absolute integer coordinates for the arrows. Object equations and the unit
have coefficients in the ring of integers. Both lists of coordinates generate
as rings (so one can include generators of the coefficient ring). The target
is a list of polynomials, not a supplied algebra presentation over the object
ring. To compile, add its graph equations. We prove equality of ideals, not
just agreement on field-valued points. No algorithm for choosing coordinates
on an abstract scheme or recognizing valid stack presentations is asserted.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
universe u v i
namespace Positive.Whole.AtlasPresentation
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation
open Descent AtlasComparison AtlasYoneda StackTransport PlaceSyntax PlaceDeep
open MvPolynomial

section Algebra
variable {U A : Type} [CommRing U] [CommRing A] [Algebra U A] {d w k : ℕ}

/-- The submitted relations over ℤ followed by the graph of the target. -/
def graph (x : Fin k → U) (f : Fin w → MvPolynomial (Fin d) ℤ)
    (t : Fin k → MvPolynomial (Fin d) ℤ) : Fin (w + k) → MvPolynomial (Fin d) U :=
  Fin.append (fun j => MvPolynomial.map (algebraMap ℤ U) (f j))
    (fun j => MvPolynomial.map (algebraMap ℤ U) (t j) - C (x j))

/-- Change an absolute presentation of `A` into a presentation over `U`.
The converse containment uses a ring map from `A` to the graph quotient:
checking it on the generators of `U` is exactly where the target is used. -/
theorem graph_kernel (x : Fin k → U) (hx : Subring.closure (Set.range x) = ⊤)
    (y : Fin d → A) (hy : Subring.closure (Set.range y) = ⊤)
    (f : Fin w → MvPolynomial (Fin d) ℤ) (t : Fin k → MvPolynomial (Fin d) ℤ)
    (hf : Ideal.span (Set.range f) = RingHom.ker (aeval y))
    (ht : ∀ j, aeval y (t j) = algebraMap U A (x j)) :
    Ideal.span (Set.range (graph x f t)) = RingHom.ker (aeval (R := U) y) := by
  let I := Ideal.span (Set.range (graph x f t))
  let m : MvPolynomial (Fin d) ℤ →+* MvPolynomial (Fin d) U := MvPolynomial.map (algebraMap ℤ U)
  have left (j : Fin w) : graph x f t (Fin.castAdd k j) = m (f j) := Fin.append_left _ _ _
  have right (j : Fin k) : graph x f t (Fin.natAdd w j) = m (t j) - C (x j) :=
    Fin.append_right _ _ _
  have compat (p : MvPolynomial (Fin d) ℤ) : aeval y (m p) = aeval y p :=
    aeval_map_algebraMap U y p
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval y (graph x f t j) = 0
    cases j using Fin.addCases with
    | left j =>
      rw [left, compat]
      change f j ∈ RingHom.ker (aeval (R := ℤ) y)
      rw [← hf]
      exact Ideal.subset_span (Set.mem_range_self j)
    | right j => rw [right, map_sub, compat, ht, aeval_C, sub_self]
  let q := Ideal.Quotient.mk I
  let e := (aeval (R := ℤ) y).toRingHom
  have he : Function.Surjective e := eval_onto y hy
  have hker : RingHom.ker e ≤ RingHom.ker (q.comp m) := by
    change RingHom.ker (aeval (R := ℤ) y) ≤ _
    rw [← hf]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change q (m (f j)) = 0
    rw [← left]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  let g := e.liftOfSurjective he ⟨q.comp m,hker⟩
  have hg (p) : g (aeval y p) = q (m p) :=
    RingHom.liftOfSurjective_comp_apply e he ⟨q.comp m,hker⟩ p
  have ha : g.comp (algebraMap U A) = q.comp C := by
    have hle : Subring.closure (Set.range x) ≤ (g.comp (algebraMap U A)).eqLocus (q.comp C) := by
      apply Subring.closure_le.mpr
      rintro _ ⟨j,rfl⟩
      change g (algebraMap U A (x j)) = q (C (x j))
      rw [← ht, hg, ← sub_eq_zero, ← map_sub, ← right]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
    rw [hx] at hle
    exact RingHom.ext fun a => hle (show a ∈ (⊤ : Subring U) from trivial)
  have hid : g.comp (aeval (R := U) y).toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change g (aeval y (C a)) = q (C a)
      rw [aeval_C]
      exact DFunLike.congr_fun ha a
    · intro j
      change g (aeval y (X j : MvPolynomial (Fin d) U)) = q (X j)
      rw [aeval_X, ← aeval_X (R := ℤ) y j, hg]
      simp only [m, map_X]
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← hid, RingHom.comp_apply, show (aeval (R := U) y).toRingHom p = 0 from hp, map_zero]
end Algebra

/-! ## The finite alphabet and its compiler -/

abbrev ZPoly := PolyCode ℤ
/-- Field and prime names; absolute arrow relations and composition;
source and target; inverse; object relations and units. -/
abbrev Raw := (List ComplexCode × List (List ComplexCode)) × (List ZPoly × List ZPoly) ×
  (List ZPoly × List ZPoly) × List ZPoly × (List Equation × List Equation)

def embed (a : ZPoly) : ZeroJoin.Code := a.map fun z => (z.1, [([],z.2)])

def targetEq (j : ℕ) (a : ZPoly) : ZeroJoin.Code := ([], [([j],-1)]) :: embed a

def compile (a : Raw) : Input :=
  let t := a.2.2.1.2
  (a.1, (a.2.1.1.map embed ++ List.ofFn (fun j : Fin t.length => targetEq j.val (t.get j)),
    a.2.1.2.map embed), (a.2.2.1.1.map embed, a.2.2.2.1.map embed), a.2.2.2.2)

/-- The graph construction needs neither a membership oracle nor a search. -/
theorem computable_compile : Computable compile := by
  apply eff_iff_computable.mp
  eff_intro a
  unfold compile targetEq embed
  eff

def run (a : Raw) : Part Reply := program.{u,v} (prepare (compile a))

theorem partrec_run : Partrec run.{u,v} :=
  partrec_program.comp (computable_prepare.comp computable_compile)

section Reading
variable {U : Type} [CommRing U] {k : ℕ} (x : Fin k → U) (d : ℕ)

theorem unpack_embed (a : ZPoly) : unpack k d (embed a) =
    MvPolynomial.map (algebraMap ℤ (MvPolynomial (Fin k) ℤ)) (decodePoly id d a) := by
  induction a with
  | nil => simp [unpack,embed,decodePoly]
  | cons a l ih =>
    simp only [unpack,embed,decodePoly,List.map_cons,List.sum_cons,map_add] at *
    rw [ih]
    simp [map_list_prod, List.map_map, Function.comp_def, apply_dite]

theorem read_embed (a : ZPoly) : readPoly x d (embed a) =
    MvPolynomial.map (algebraMap ℤ U) (decodePoly id d a) := by
  rw [readPoly,unpack_embed, MvPolynomial.map_map]
  exact congrArg (fun h : ℤ →+* U => MvPolynomial.map h (decodePoly id d a)) (RingHom.ext_int _ _)

theorem read_target (j : Fin k) (a : ZPoly) : readPoly x d (targetEq j.val a) =
    MvPolynomial.map (algebraMap ℤ U) (decodePoly id d a) - C (x j) := by
  rw [← read_embed x d a]
  simp [readPoly, targetEq, unpack, decodePoly, j.isLt, sub_eq_add_neg, add_comm]

def both (a : ZPoly) : MvPolynomial (Fin d ⊕ Fin d) ℤ :=
  MvPolynomial.rename (finSumFinEquiv.symm : Fin (d+d) → Fin d ⊕ Fin d) (decodePoly id (d+d) a)

theorem join_embed (a : ZPoly) : readJoin x d (embed a) =
    MvPolynomial.map (algebraMap ℤ U) (both d a) := by
  rw [readJoin,unpackSum,MvPolynomial.map_rename, ← readPoly,read_embed,both,MvPolynomial.map_rename]
  rfl
end Reading

/-- Typed lists for interpreting a raw input. No proofs or semantic objects
occur in the word `raw`. -/
structure Equations (d w k r : ℕ) where
  names : List ComplexCode
  places : List (List ComplexCode)
  rel : Fin w → ZPoly
  mul : Fin d → ZPoly
  src : Fin k → ZPoly
  tgt : Fin k → ZPoly
  inv : Fin d → ZPoly
  obj : Fin r → Equation
  unit : Fin d → Equation

namespace Equations
variable {d w k r : ℕ} (L : Equations d w k r)

def raw : Raw :=
  ((L.names,L.places), (List.ofFn L.rel,List.ofFn L.mul), (List.ofFn L.src,List.ofFn L.tgt),
    List.ofFn L.inv, (List.ofFn L.obj,List.ofFn L.unit))

def relations : Fin (w + k) → ZeroJoin.Code :=
  Fin.append (embed ∘ L.rel) (fun j => targetEq j.val (L.tgt j))

theorem read_relations {U : Type} [CommRing U] (x : Fin k → U) :
    (fun j => readPoly x d (L.relations j)) = graph x (decodePoly id d ∘ L.rel)
      (decodePoly id d ∘ L.tgt) := by
  funext j
  cases j using Fin.addCases with
  | left j => simp only [relations,graph,Fin.append_left,Function.comp_apply,read_embed]
  | right j => simp only [relations,graph,Fin.append_right,Function.comp_apply,read_target]

private theorem target_list (f : Fin k → ZPoly) :
    List.ofFn (fun j : Fin (List.ofFn f).length => targetEq j.val ((List.ofFn f).get j)) =
      List.ofFn (fun j : Fin k => targetEq j.val (f j)) := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp

theorem represents {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
    (hK : K = genField (L.names.map decodeComplex))
    (hs : L.places.map (List.map (integer K)) = rows) :
    PlaceRaw.Represents (compile L.raw) K rows L.relations (embed ∘ L.mul) (embed ∘ L.src)
      (decodePoly (integer K) k ∘ L.obj) (decodePoly (integer K) k ∘ L.unit) (embed ∘ L.inv) := by
  refine ⟨hK,hs,?_,List.map_ofFn,List.map_ofFn,List.map_ofFn,List.map_ofFn,List.map_ofFn⟩
  change (List.ofFn L.rel).map embed ++ _ = _
  rw [List.map_ofFn, List.ofFn_add (f := L.relations)]
  congr 1
  · congr 1
    funext j
    exact (Fin.append_left _ _ j).symm
  · simp only [relations, Fin.append_right]
    exact target_list L.tgt
end Equations

/-! ## Interpretation on the original schemes -/

section Geometry
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
  {S : Finset (FinPlace K)} {D : Atlas (placeOpen K (products rows)).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] {d w k r : ℕ}

/-- Choices of affine coordinates only. No relative presentation, stack,
operations in coordinates, or chart of the search is supplied. -/
structure Coordinates (D : Atlas (placeOpen K (products rows)).toScheme)
    (U A B : Type) [CommRing U] [CommRing A] [CommRing B] (d k : ℕ) where
  u : D.U ≅ Spec (CommRingCat.of U)
  a : D.R ≅ Spec (CommRingCat.of A)
  b : pullback D.t D.s ≅ Spec (CommRingCat.of B)
  x : Fin k → U
  y : Fin d → A
  objects : Subring.closure (Set.range x) = ⊤
  arrows : Subring.closure (Set.range y) = ⊤

variable {P : Coordinates D U A B d k} {L : Equations d w k r}

@[instance_reducible] def Coordinates.base (P : Coordinates D U A B d k) : Algebra (𝓞 K) U :=
  (ZeroJoin.pull P.u (Iso.refl (Spec (CommRingCat.of (𝓞 K))))
    (D.p ≫ (placeOpen K (products rows)).ι)).toAlgebra

@[instance_reducible] def Coordinates.target (P : Coordinates D U A B d k) : Algebra U A :=
  (ZeroJoin.pull P.a P.u D.t).toAlgebra

def Coordinates.pair (P : Coordinates D U A B d k) : Fin d ⊕ Fin d → B :=
  Sum.elim (ZeroJoin.pull P.b P.a (pullback.fst D.t D.s) ∘ P.y)
    (ZeroJoin.pull P.b P.a (pullback.snd D.t D.s) ∘ P.y)

/-- Ordinary equations: the two projections are tested in precisely the same
way. In particular the target has not already been built into the relations. -/
structure Realizes (L : Equations d w k r) (P : Coordinates D U A B d k) : Prop where
  field : K = genField (L.names.map decodeComplex)
  places : L.places.map (List.map (integer K)) = rows
  obj : letI := P.base
        Ideal.span (Set.range (decodePoly (integer K) k ∘ L.obj)) =
          RingHom.ker (aeval (R := 𝓞 K) P.x)
  rel : Ideal.span (Set.range (decodePoly id d ∘ L.rel)) = RingHom.ker (aeval (R := ℤ) P.y)
  src : ∀ j, aeval P.y (decodePoly id d (L.src j)) = ZeroJoin.pull P.a P.u D.s (P.x j)
  tgt : ∀ j, aeval P.y (decodePoly id d (L.tgt j)) = ZeroJoin.pull P.a P.u D.t (P.x j)
  unit : letI := P.base
         ∀ j, aeval P.x (decodePoly (integer K) k (L.unit j)) = ZeroJoin.pull P.u P.a D.unit (P.y j)
  inv : ∀ j, aeval P.y (decodePoly id d (L.inv j)) = ZeroJoin.pull P.a P.a D.inv (P.y j)
  mul : ∀ j, aeval P.pair (both d (L.mul j)) = ZeroJoin.pull P.b P.a D.mul (P.y j)

namespace Realizes
variable (H : Realizes L P)

/-- The actual relative presentation is derived from the absolute input. -/
def chart : letI := P.target; Chart D U A B d (w+k) k := by
  letI := P.target
  refine ⟨P.u,P.a,P.b,rfl,ofEquations P.y P.arrows
    (fun j => readPoly P.x d (L.relations j)) ?_,P.x,P.objects⟩
  rw [L.read_relations]
  exact graph_kernel P.x P.objects P.y P.arrows _ _ H.rel H.tgt

include H in
theorem prepared (h : Presents S rows) :
    WellFormed (prepare (compile L.raw)) ∧
    PlaceSyntax.parse (prepare (compile L.raw)) = some (prepare (compile L.raw)) := by
  have hw := (wellFormed_prepare _).mpr ((readable_iff _).mp
    (readable_of_represents (L.represents H.field H.places) h))
  exact ⟨hw,(parse_some _ _).mpr ⟨(prepare_idem _).symm,hw⟩⟩

omit [NumberField K] in
theorem source : letI := P.target
    H.chart.SourceRep (fun j => readPoly P.x d (embed (L.src j))) := by
  let := P.target
  intro j
  change aeval P.y (readPoly P.x d (embed (L.src j))) = _
  rw [read_embed, aeval_map_algebraMap]
  exact H.src j

omit [NumberField K] in
theorem multiply : letI := P.target
    H.chart.JoinRep (fun j => readJoin P.x d (embed (L.mul j))) := by
  let := P.target
  intro j
  change eval₂ (H.chart.second.comp (algebraMap U A)) P.pair
    (readJoin P.x d (embed (L.mul j))) = _
  rw [join_embed, eval₂_map, RingHom.ext_int
    ((H.chart.second.comp (algebraMap U A)).comp (algebraMap ℤ U)) (algebraMap ℤ B)]
  exact H.mul j

variable [GroupoidLaws D]

omit [NumberField K] in
theorem operations : letI := P.target; letI := P.base
    OperationEquations H.chart
      (fun j => aeval P.x (decodePoly (integer K) k (L.unit j)))
      (fun j => aeval P.y (readPoly P.x d (embed (L.inv j))))
      (fun j => readJoin P.x d (embed (L.mul j))) := by
  let := P.target
  let := P.base
  simp only [H.unit, read_embed, aeval_map_algebraMap, H.inv]
  exact OperationEquations.of_laws H.multiply

end Realizes

/-! ## Interpreting the equations on arbitrary affine tests

Over a fixed affine test mapping to the base, solutions of the object
relations are the lifts to the chart. Between two such lifts, solutions of
the arrow and endpoint equations are the morphisms in the given fibre.
These statements use neither the stack condition nor the groupoid laws. -/
section AffineTests
variable {T : Type} [CommRing T]

private theorem point_of_values {X : Scheme.{0}} {R C : Type}
    [CommRing R] [CommRing C] [Algebra R C] {n m : ℕ}
    (e : X ≅ Sp C) (v : Fin n → C) (hv : Subring.closure (Set.range v) = ⊤)
    (f : Fin m → MvPolynomial (Fin n) R)
    (hf : Ideal.span (Set.range f) = RingHom.ker (aeval v))
    (ρ : R →+* T) (x : Fin n → T) (hx : ∀ j, eval₂Hom ρ x (f j) = 0) :
    ∃ a : Sp T ⟶ X, (coord e a).comp (algebraMap R C) = ρ ∧ coord e a ∘ v = x := by
  let q := (aeval (R := R) v).toRingHom
  have hq : Function.Surjective q := eval_onto v hv
  have ker : RingHom.ker q ≤ RingHom.ker (eval₂Hom ρ x) := by
    change RingHom.ker (aeval (R := R) v) ≤ _
    rw [← hf]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hx j
  let g := q.liftOfSurjective hq ⟨eval₂Hom ρ x,ker⟩
  have hg (p) : g (aeval v p) = eval₂Hom ρ x p :=
    RingHom.liftOfSurjective_comp_apply q hq ⟨eval₂Hom ρ x,ker⟩ p
  let a := Spec.map (CommRingCat.ofHom g) ≫ e.inv
  have ha : coord e a = g := by
    apply ZeroJoin.ring_ext
    rw [coord_spec]
    simp only [a,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨a,?_,?_⟩ <;> rw [ha]
  · apply RingHom.ext
    intro z
    rw [RingHom.comp_apply,← aeval_C v z,hg,eval₂Hom_C]
  · funext j
    rw [Function.comp_apply,← aeval_X (R := R) v j,hg]
    simp

private theorem values_injective {X : Scheme.{0}} {C : Type} [CommRing C] {n : ℕ}
    (e : X ≅ Sp C) (v : Fin n → C) (hv : Subring.closure (Set.range v) = ⊤) :
    Function.Injective (fun a : Sp T ⟶ X => coord e a ∘ v) := by
  intro a b h
  have le : Subring.closure (Set.range v) ≤ (coord e a).eqLocus (coord e b) := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun h i
  rw [hv] at le
  exact coord_inj e (RingHom.ext fun t => le (show t ∈ (⊤ : Subring C) from trivial))

def Equations.ObjectValues (L : Equations d w k r) (ρ : 𝓞 K →+* T) (x : Fin k → T) : Prop :=
  ∀ j, eval₂Hom ρ x (decodePoly (integer K) k (L.obj j)) = 0

def Equations.ArrowValues (L : Equations d w k r) (x x' : Fin k → T) (y : Fin d → T) : Prop :=
  (∀ j, aeval y (decodePoly id d (L.rel j)) = 0) ∧
  (∀ j, aeval y (decodePoly id d (L.src j)) = x j) ∧
  (∀ j, aeval y (decodePoly id d (L.tgt j)) = x' j)

namespace Realizes
variable (H : Realizes L P)

private theorem integer_eval {E : Type} [CommRing E] (f : A →+* E)
    (y : Fin d → A) (p : MvPolynomial (Fin d) ℤ) :
    aeval (f ∘ y) p = f (aeval y p) := by
  rw [map_aeval,RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ E)]
  rfl

omit [NumberField K] in
private theorem over_iff (P : Coordinates D U A B d k)
    (b : Sp T ⟶ (placeOpen K (products rows)).toScheme) (a : Sp T ⟶ D.U) :
    letI := P.base
    a ≫ D.p = b ↔ (coord P.u a).comp (algebraMap (𝓞 K) U) =
      coord (Iso.refl _) (b ≫ (placeOpen K (products rows)).ι) := by
  change _ ↔ (coord P.u a).comp (ZeroJoin.pull P.u (Iso.refl _)
    (D.p ≫ (placeOpen K (products rows)).ι)) = coord (Iso.refl _) _
  rw [← coord_comp,← Category.assoc,(coord_inj _).eq_iff,cancel_mono]

/-- Solutions over any base test `b`, not only fields or reduced rings. -/
def objectEquiv (b : Sp T ⟶ (placeOpen K (products rows)).toScheme) :
    (Over.mk b ⟶ Over.mk D.p) ≃ {x : Fin k → T //
      L.ObjectValues (coord (Iso.refl _) (b ≫ (placeOpen K (products rows)).ι)) x} := by
  let := P.base
  let ρ := coord (Iso.refl _) (b ≫ (placeOpen K (products rows)).ι)
  refine Equiv.ofBijective (fun a => ⟨coord P.u a.left ∘ P.x,?_⟩) ?_
  · intro j
    have hv : decodePoly (integer K) k (L.obj j) ∈ RingHom.ker (aeval (R := 𝓞 K) P.x) := by
      rw [← H.obj]; exact Ideal.subset_span ⟨j,rfl⟩
    have eq := congrArg (coord P.u a.left) (RingHom.mem_ker.mp hv)
    rw [map_aeval,(over_iff P b a.left).mp (Over.w a),map_zero] at eq
    exact eq
  · constructor
    · intro a a' e
      apply Over.OverMorphism.ext
      exact values_injective P.u P.x P.objects (congrArg Subtype.val e)
    · rintro ⟨x,hx⟩
      obtain ⟨a,ha,he⟩ := point_of_values P.u P.x P.objects _ H.obj ρ x hx
      exact ⟨Over.homMk a ((over_iff P b a).mpr ha), Subtype.ext he⟩

omit [NumberField K] in
theorem objectEquiv_apply {b : Sp T ⟶ (placeOpen K (products rows)).toScheme}
    (a : Over.mk b ⟶ Over.mk D.p) :
    (H.objectEquiv b a).val = coord P.u a.left ∘ P.x := rfl

def arrowEquiv (x x' : Sp T ⟶ D.U) :
    {a : Sp T ⟶ D.R // a ≫ D.s = x ∧ a ≫ D.t = x'} ≃
      {y // L.ArrowValues (coord P.u x ∘ P.x) (coord P.u x' ∘ P.x) y} := by
  have src (a : Sp T ⟶ D.R) j : aeval (coord P.a a ∘ P.y) (decodePoly id d (L.src j)) =
      coord P.u (a ≫ D.s) (P.x j) := by
    rw [integer_eval,H.src,coord_comp P.a P.u]; rfl
  have tgt (a : Sp T ⟶ D.R) j : aeval (coord P.a a ∘ P.y) (decodePoly id d (L.tgt j)) =
      coord P.u (a ≫ D.t) (P.x j) := by
    rw [integer_eval,H.tgt,coord_comp P.a P.u]; rfl
  refine Equiv.ofBijective (fun a => ⟨coord P.a a.val ∘ P.y,?_⟩) ?_
  · refine ⟨?_,?_,?_⟩
    · intro j
      have hv : decodePoly id d (L.rel j) ∈ RingHom.ker (aeval (R := ℤ) P.y) := by
        rw [← H.rel]; exact Ideal.subset_span ⟨j,rfl⟩
      rw [integer_eval,RingHom.mem_ker.mp hv,map_zero]
    · intro j; rw [src,a.property.1]; rfl
    · intro j; rw [tgt,a.property.2]; rfl
  · constructor
    · intro a a' e
      exact Subtype.ext (values_injective P.a P.y P.arrows (congrArg Subtype.val e))
    · rintro ⟨y,hy,hs,ht⟩
      obtain ⟨a,_,he⟩ := point_of_values P.a P.y P.arrows _ H.rel (algebraMap ℤ T) y hy
      refine ⟨⟨a,?_,?_⟩,Subtype.ext he⟩
      · apply values_injective P.u P.x P.objects
        funext j
        dsimp only [Function.comp_apply]
        rw [← src,he]; exact hs j
      · apply values_injective P.u P.x P.objects
        funext j
        dsimp only [Function.comp_apply]
        rw [← tgt,he]; exact ht j

variable {F : Target.{v,u} (placeOpen K (products rows)).toScheme} (M : Presentation F D)
  {b : Sp T ⟶ (placeOpen K (products rows)).toScheme} (x x' : Over.mk b ⟶ Over.mk D.p)

/-- The two projection equations pick out exactly the morphisms of the
classified objects, including their automorphisms when `x = x'`. -/
def homEquiv : ((res F x).obj M.A ⟶ (res F x').obj M.A) ≃
    {y // L.ArrowValues (H.objectEquiv b x).val (H.objectEquiv b x').val y} :=
  (M.code x x').trans (H.arrowEquiv x.left x'.left)

omit [NumberField K] in
theorem homEquiv_apply (f : (res F x).obj M.A ⟶ (res F x').obj M.A) :
    (H.homEquiv M x x' f).val = coord P.a (M.code x x' f).val ∘ P.y := rfl

omit [NumberField K] in
theorem homEquiv_unit (j : Fin d) :
    eval₂Hom (coord (Iso.refl _) (b ≫ (placeOpen K (products rows)).ι))
      (H.objectEquiv b x).val (decodePoly (integer K) k (L.unit j)) =
        (H.homEquiv M x x (𝟙 _)).val j := by
  let := P.base
  rw [H.homEquiv_apply,H.objectEquiv_apply,M.unit,Function.comp_apply,coord_comp P.u P.a,
    RingHom.comp_apply,← H.unit,map_aeval,(over_iff P b x.left).mp (Over.w x)]
  rfl

include H in
omit [NumberField K] in
private theorem join_coord (a c : Sp T ⟶ D.R) (h : a ≫ D.t = c ≫ D.s) (j : Fin d) :
    aeval (Sum.elim (coord P.a a ∘ P.y) (coord P.a c ∘ P.y)) (both d (L.mul j)) =
      coord P.a (D.join a c h) (P.y j) := by
  let := P.target
  change _ = coord H.chart.r _ (H.chart.P.val j)
  rw [H.chart.join_value H.multiply,join_embed,eval₂_map,
    RingHom.ext_int ((coord H.chart.u (c ≫ D.t)).comp (algebraMap ℤ U)) (algebraMap ℤ T)]
  rfl

omit [NumberField K] in
theorem homEquiv_comp (x'' : Over.mk b ⟶ Over.mk D.p)
    (f : (res F x).obj M.A ⟶ (res F x').obj M.A)
    (g : (res F x').obj M.A ⟶ (res F x'').obj M.A) (j : Fin d) :
    aeval (Sum.elim (H.homEquiv M x x' f).val (H.homEquiv M x' x'' g).val) (both d (L.mul j)) =
      (H.homEquiv M x x'' (f ≫ g)).val j := by
  simp only [homEquiv_apply,M.comp,Function.comp_apply]
  exact H.join_coord _ _ _ _

omit [NumberField K] in
private theorem reverse_eq {W : Scheme.{0}} [GroupoidLaws D] {a c : W ⟶ D.R}
    (h : c ≫ D.t = a ≫ D.s) (he : D.join c a h = (a ≫ D.t) ≫ D.unit) : a ≫ D.inv = c := by
  refine (GroupoidLaws.left (D := D) (a ≫ D.inv)).symm.trans ?_
  refine Eq.trans ?_ (join_divide (D := D) c a h)
  apply Datum.join_congr (D := D) _ rfl
  rw [Category.assoc,D.inv_s_assoc,← Category.assoc,he]

omit [NumberField K] in
theorem homEquiv_inv [GroupoidLaws D] (f : (res F x).obj M.A ≅ (res F x').obj M.A) (j : Fin d) :
    aeval (H.homEquiv M x x' f.hom).val (decodePoly id d (L.inv j)) =
      (H.homEquiv M x' x f.inv).val j := by
  have he : (M.code x x' f.hom).val ≫ D.inv = (M.code x' x f.inv).val := by
    apply reverse_eq ((M.code x' x f.inv).property.2.trans (M.code x x' f.hom).property.1.symm)
    rw [← M.comp,Iso.inv_hom_id,M.unit,(M.code x x' f.hom).property.2]
  rw [homEquiv_apply,homEquiv_apply,integer_eval,H.inv,← RingHom.comp_apply,← coord_comp,he]
  rfl
end Realizes
end AffineTests

/-! ## The actual decoded Galois records -/

/-- Equations for a Galois packet, using only the input polynomials and field
arithmetic. The convention is `y σ : σ x ⟶ x`, so the first argument of the
composition table is the conjugate of the arrow with label `τ`. -/
structure Equations.DescentEquations (L : Equations d w k r)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [Algebra K E]
    (x : Fin k → E) (y : (E ≃ₐ[K] E) → Fin d → E) : Prop where
  obj : ∀ j, eval₂Hom ((algebraMap K E).comp (algebraMap (𝓞 K) K)) x
    (decodePoly (integer K) k (L.obj j)) = 0
  rel : ∀ σ j, aeval (y σ) (decodePoly id d (L.rel j)) = 0
  src : ∀ σ j, aeval (y σ) (decodePoly id d (L.src j)) = σ (x j)
  tgt : ∀ σ j, aeval (y σ) (decodePoly id d (L.tgt j)) = x j
  unit : ∀ j, eval₂Hom ((algebraMap K E).comp (algebraMap (𝓞 K) K)) x
    (decodePoly (integer K) k (L.unit j)) = y 1 j
  inv : ∀ σ j, aeval (y σ) (decodePoly id d (L.inv j)) = σ (y σ⁻¹ j)
  mul : ∀ (σ τ : E ≃ₐ[K] E) j, aeval (Sum.elim (σ ∘ y τ) (y σ)) (both d (L.mul j)) = y (σ * τ) j

open IntermediateField in
/-- The field is recovered from the word, and there is exactly one labelled
arrow per automorphism. This arithmetic conclusion is not asserted to suffice
for extension over the integral model. -/
def Equations.Printed (L : Equations d w k r) (K : IntermediateField ℚ ℂ) [NumberField K]
    (z : Word) : Prop :=
  let E := genField [(PlaceCodes.read z).1]
  ∃ h : K ≤ E, letI : Algebra K E := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Module.Finite K E ∧ IsGalois K E ∧ ((PlaceCodes.read z).2.2.map Prod.fst).Nodup ∧
    ∃ (α : E) (_ : ℚ⟮α⟯ = ⊤) (e : Fin (Module.finrank K E) ≃ (E ≃ₐ[K] E))
      (x : Fin k → E) (y : (E ≃ₐ[K] E) → Fin d → E),
      PlaceCodes.read z = (inclQbar E α, List.ofFn (inclQbar E ∘ x),
        List.ofFn fun i => (inclQbar E (e i α), List.ofFn (inclQbar E ∘ y (e i)))) ∧
      L.DescentEquations K E x y

variable [GroupoidLaws D]
namespace Realizes
variable (H : Realizes L P) (h : Presents S rows)

section Packet
variable {E : IntermediateField ℚ ℂ} [Algebra K E] {Z : Descent D}
  (G : Z.datum.Frame (affineMap K E ≫ h.generic))

private theorem reverse_arrow (σ : E ≃ₐ[K] E) :
    G.galoisArrow σ ≫ D.inv = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ G.galoisArrow σ⁻¹ := by
  have e := G.galoisArrow_mul σ σ⁻¹
  rw [mul_inv_cancel,G.galoisArrow_one] at e
  apply reverse_eq (by rw [Category.assoc,G.galoisArrow_t,G.galoisArrow_s])
  exact e.symm.trans (congrArg (· ≫ D.unit) (G.galoisArrow_t σ).symm)

omit [GroupoidLaws D] in
private theorem base_map (P : Coordinates D U A B d k) : letI := P.base
    (coord P.u G.anchor).comp (algebraMap (𝓞 K) U) =
      (algebraMap K E).comp (algebraMap (𝓞 K) K) := by
  change (coord P.u G.anchor).comp (ZeroJoin.pull P.u (Iso.refl _)
    (D.p ≫ (placeOpen K (products rows)).ι)) = _
  rw [← coord_comp]
  apply ZeroJoin.ring_ext
  rw [coord_spec,Iso.refl_hom,Category.comp_id,← Category.assoc,G.anchor_over,
    Category.assoc,h.generic_over,affineMap,affineMap,← Spec.map_comp]
  rfl

include H in
theorem descent : L.DescentEquations K E (coord P.u G.anchor ∘ P.x)
    (fun σ => coord P.a (G.galoisArrow σ) ∘ P.y) := by
  let := P.base
  have ev (p : MvPolynomial (Fin k) (𝓞 K)) :
      eval₂Hom ((algebraMap K E).comp (algebraMap (𝓞 K) K)) (coord P.u G.anchor ∘ P.x) p =
        coord P.u G.anchor (aeval P.x p) := by
    rw [map_aeval,base_map h G P]; rfl
  constructor
  · intro j
    have hv : decodePoly (integer K) k (L.obj j) ∈ RingHom.ker (aeval (R := 𝓞 K) P.x) := by
      rw [← H.obj]; exact Ideal.subset_span ⟨j,rfl⟩
    rw [ev,RingHom.mem_ker.mp hv,map_zero]
  · intro σ j
    have hv : decodePoly id d (L.rel j) ∈ RingHom.ker (aeval (R := ℤ) P.y) := by
      rw [← H.rel]; exact Ideal.subset_span ⟨j,rfl⟩
    rw [integer_eval,RingHom.mem_ker.mp hv,map_zero]
  · intro σ j
    rw [integer_eval,H.src,← RingHom.comp_apply,← coord_comp,G.galoisArrow_s,coord_pre]
    rfl
  · intro σ j
    rw [integer_eval,H.tgt,← RingHom.comp_apply,← coord_comp,G.galoisArrow_t]
    rfl
  · intro j
    rw [ev,H.unit,← RingHom.comp_apply,← coord_comp,G.galoisArrow_one]
    rfl
  · intro σ j
    rw [integer_eval,H.inv,← RingHom.comp_apply,← coord_comp,reverse_arrow h G σ,coord_pre]
    rfl
  · intro σ τ j
    rw [Function.comp_apply,G.galoisArrow_mul,← H.join_coord,coord_pre]
    rfl
end Packet

omit [NumberField K] [GroupoidLaws D] in
private theorem joint_coord {E : IntermediateField ℚ ℂ} [NumberField E]
    (P : Coordinates D U A B d k) (x : Sp E ⟶ D.U) :
    coord P.u (jointBase E ≫ x) = (inclQbar E).toRingHom.comp (coord P.u x) := by
  apply ZeroJoin.ring_ext
  change _ = Spec.map (CommRingCat.ofHom (coord P.u x) ≫ CommRingCat.ofHom (inclQbar E).toRingHom)
  rw [Spec.map_comp,coord_spec,coord_spec,Category.assoc]
  rfl

/-- No search or certificate assumption is needed to read off all equations
from a word representing an actual integral descent datum. -/
theorem printed {z : Word} {Z : Descent D}
    (hz : letI := P.target; Framed H.chart h.generic z Z) : L.Printed K z := by
  let := P.target
  obtain ⟨E,_,le,gal,G,recG⟩ := hz
  let : Algebra K E := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have fin := Module.Finite.of_restrictScalars_finite ℚ K E
  have eq := recG.field
  have keys := recG.keys
  obtain ⟨α,hα,n,e,he⟩ := recG
  have en : n = Module.finrank K E := (Nat.card_fin n).symm.trans
    ((Nat.card_congr e).trans (IsGalois.card_aut_eq_finrank K E))
  subst n
  subst E
  refine ⟨le,fin,gal,keys,α,hα,e,_,_,?_,H.descent h G⟩
  refine he.trans ?_
  unfold payload
  rw [show H.chart.u = P.u from rfl,joint_coord P G.anchor]
  rfl

variable {F : Target.{v,u} (placeOpen K (products rows)).toScheme}
  [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
  [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
  (M : Presentation F D)

/-- Application of Theorem 3.2 to the original classifier. Neither the proof
of the promise nor the interpretation is passed to `compile` or `program`. -/
theorem answer (hc : CertificateCondition D h.generic) : letI := P.target
    ∃! l, PlaceBoundary.Answer program.{u,v} (prepare (compile L.raw)) H.chart M h.generic l := by
  let := P.target
  let := P.base
  have had : Admits.{u,v} (compile L.raw) (ExactList H.chart M h.generic) := by
    have ha := Admits.chart K rows d (w+k) k r _ _ _ _ _ _ (L.represents H.field H.places)
      S h D F (AtlasReduction.fromPresentation M) U A B H.chart rfl H.operations H.source H.obj
      (certificates_of_condition H.chart h.generic hc)
    rw [AtlasReduction.present_fromPresentation M] at ha
    exact ha
  exact unique_answer had.prepared.2

/-- Same finite program for the sufficient lift condition. The estimate is
not deduced from bare local lifting. -/
theorem answer_of_lift (hl : letI := P.target; EstimatedLift.{i} H.chart h.generic) :
    letI := P.target
    ∃! l, PlaceBoundary.Answer program.{u,v} (prepare (compile L.raw)) H.chart M h.generic l := by
  let := P.target
  exact H.answer h M (condition_of_estimated_lift H.chart h.generic hl)

/-- The executable statement on the new alphabet. For each generic object,
there is exactly one denoting position iff it extends up to isomorphism.
The stronger `answer` above also gives `Answer.galois` and `Answer.models`. -/
theorem run_once (hc : CertificateCondition D h.generic) : letI := P.target
    ∃ l, run.{u,v} L.raw = Part.some (some l) ∧
      (∀ z ∈ l, L.Printed K z ∧ ∃ Y, Denotes H.chart M h.generic z Y) ∧
      (∀ Y, (restrictStack F h.generic).essImage Y ↔
        ∃! j, Denotes H.chart M h.generic (l.get j) Y) ∧
      ∀ j j' Y Y', Denotes H.chart M h.generic (l.get j) Y →
        Denotes H.chart M h.generic (l.get j') Y' → (j = j' ↔ Nonempty (Y ≅ Y')) := by
  let := P.target
  obtain ⟨l,hl,_⟩ := H.answer h M hc
  refine ⟨l,hl.reply,?_,hl.complete,hl.separates⟩
  intro z hz
  obtain ⟨Y,Z,hZ,e⟩ := hl.sound z hz
  exact ⟨H.printed h hZ,Y,Z,hZ,e⟩
end Realizes
end Geometry

/-! ## Coverage of affine presentations, independently of the promise -/

section Generation
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
  {S : Finset (FinPlace K)} {D : Atlas (placeOpen K (products rows)).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] {d w k : ℕ}

private theorem relations_for {R α : Type} [CommRing R] [IsNoetherianRing R] [Algebra R A]
    (y : Fin d → A) (dec : α → R) (onto : Function.Surjective dec) :
    ∃ (w : ℕ) (f : Fin w → PolyCode α),
      Ideal.span (Set.range (decodePoly dec d ∘ f)) = RingHom.ker (aeval (R := R) y) := by
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker (aeval (R := R) y))
  choose f hf using fun j => surjective_decodePoly dec d onto (s.toList.get j)
  have he : Set.range (decodePoly dec d ∘ f) = (s : Set (MvPolynomial (Fin d) R)) := by
    ext p
    simp only [Set.mem_range,Function.comp_apply,hf,← List.mem_iff_get,Finset.mem_toList,
      Finset.mem_coe]
  exact ⟨_,f,by rw [he,hs]⟩

private theorem onto_both (d : ℕ) : Function.Surjective (both d) :=
  (MvPolynomial.rename_surjective (R := ℤ)
    (finSumFinEquiv.symm : Fin (d+d) ≃ Fin d ⊕ Fin d) finSumFinEquiv.symm.surjective).comp
      (surjective_decodePoly id (d+d) Function.surjective_id)

omit [NumberField K] in
/-- Every function on the scheme of composable pairs is a polynomial over ℤ
in two copies of the absolute arrow coordinates. -/
theorem Coordinates.pair_onto (P : Coordinates D U A B d k) :
    Function.Surjective (aeval (R := ℤ) P.pair) := by
  let f := ZeroJoin.pull P.b P.a (pullback.fst D.t D.s)
  let g := ZeroJoin.pull P.b P.a (pullback.snd D.t D.s)
  have hcl : Subring.closure (Set.range f ∪ Set.range g) = ⊤ := closure_projections D P.u P.a P.b
  obtain ⟨_,v,hv⟩ := relations_for P.y (id : ℤ → ℤ) Function.surjective_id
  let Q := ofEquations P.y P.arrows _ hv
  intro z
  obtain ⟨p,hp⟩ := join_rep Q (algebraMap ℤ A) f g (RingHom.ext_int _ _)
    (fun a => by rw [hcl]; trivial) z
  rw [RingHom.ext_int (g.comp (algebraMap ℤ A)) (algebraMap ℤ B)] at hp
  exact ⟨p,hp⟩

/-- No relative equation, lift of a polynomial, or multiplication table
is presumed to exist. All five operation lists come from the given maps. -/
theorem Coordinates.exists_equations (P : Coordinates D U A B d k) :
    ∃ (w r : ℕ) (L : Equations d w k r), Realizes L P := by
  let := P.base
  obtain ⟨l,hl⟩ := exists_genField K
  obtain ⟨names,hn⟩ := surjective_decodeComplex.list_map l
  have hi : Function.Surjective (integer K) := by
    intro x
    obtain ⟨z,hz⟩ := surjective_decodeComplex (inclQbar K (x : K))
    exact ⟨z,integer_eq hz⟩
  obtain ⟨places,hp⟩ := hi.list_map.list_map rows
  obtain ⟨r,obj,ho⟩ := relations_for P.x (integer K) hi
  obtain ⟨w,rel,hr⟩ := relations_for P.y (id : ℤ → ℤ) Function.surjective_id
  have arr := (eval_onto (R := ℤ) P.y P.arrows).comp
    (surjective_decodePoly id d Function.surjective_id)
  have chart := (eval_onto (R := 𝓞 K) P.x P.objects).comp (surjective_decodePoly _ k hi)
  choose src hs using fun j => arr (ZeroJoin.pull P.a P.u D.s (P.x j))
  choose tgt ht using fun j => arr (ZeroJoin.pull P.a P.u D.t (P.x j))
  choose unit hu using fun j => chart (ZeroJoin.pull P.u P.a D.unit (P.y j))
  choose inv hi' using fun j => arr (ZeroJoin.pull P.a P.a D.inv (P.y j))
  choose mul hm using fun j => (P.pair_onto.comp (onto_both d)) (ZeroJoin.pull P.b P.a D.mul (P.y j))
  exact ⟨w,r,⟨names,places,rel,mul,src,tgt,inv,obj,unit⟩,
    hl.trans (congrArg genField hn.symm),hp,ho,hr,hs,ht,hu,hi',hm⟩

/-- The existing affine coordinate lemma supplies a finite type algebra
*over U*. Pass to absolute generators, so the two projections can both be
written explicitly, even for a non-flat integral model. -/
theorem exists_coordinates (D : Atlas (placeOpen K (products rows)).toScheme)
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B) (d k : ℕ),
      Nonempty (Coordinates D U A B d k) := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,⟨T⟩⟩ := PlaceCount.affine_chart D
  have hu : Algebra.FiniteType ℤ U := Algebra.FiniteType.of_surjective
    (aeval T.l) (eval_onto T.l T.generate)
  have ha : Algebra.FiniteType U A := T.P.toGenerators.finiteType
  obtain ⟨s,hs⟩ := (Algebra.FiniteType.trans hu ha).out
  refine ⟨U,A,B,_,_,_,_,k,⟨T.u,T.r,T.b,T.l,s.toList.get,T.generate,?_⟩⟩
  have he : Set.range s.toList.get = (s : Set A) := by
    ext a
    rw [Set.mem_range, ← List.mem_iff_get, Finset.mem_toList, Finset.mem_coe]
  rw [he]
  rw [Algebra.adjoin_int] at hs
  exact congrArg Subalgebra.toSubring hs
end Generation

/-! ## A checked two-projection alphabet

The extra arity check matters: after compilation the target list is part of
an untyped relation list. Neither the checks nor their completeness below
assert decidability of the geometric promise. -/
open PlaceNormalize

def Valid (a : Raw) : Prop :=
  a.2.2.1.2.length = a.2.2.1.1.length ∧ WellFormed (compile a)

theorem computable_valid : ComputablePred Valid := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  have hc := eff_iff_computable.mpr computable_compile
  eff_intro a
  unfold Valid WellFormed
  eff

private theorem list_family {α : Type} {l : List α} {n : ℕ} (h : l.length = n) :
    ∃ f : Fin n → α, List.ofFn f = l := by
  subst n
  exact ⟨l.get,List.ofFn_get l⟩

/-- In particular no projection or operation is silently padded or truncated. -/
theorem Valid.typed {a : Raw} (h : Valid a) :
    ∃ (d w k r : ℕ) (L : Equations d w k r), L.raw = a := by
  rcases a with ⟨fields,⟨rel,mul⟩,⟨src,tgt⟩,inv,obj,unit⟩
  obtain ⟨ht,_,_,⟨hi,hu⟩,_⟩ := h
  simp only [compile,List.length_map] at hi hu
  obtain ⟨t,et⟩ := list_family ht
  obtain ⟨i,ei⟩ := list_family hi
  obtain ⟨u,eu⟩ := list_family hu
  refine ⟨_,_,_,_,⟨fields.1,fields.2,rel.get,mul.get,src.get,t,i,obj.get,u⟩,?_⟩
  simp only [Equations.raw,List.ofFn_get,et,ei,eu]

private theorem clip_embed (k m : ℕ) (p : ZPoly) :
    clip k m (embed p) = embed (trim m p) := by
  simp [clip,trim,embed,List.filter_map,Function.comp_def]

private theorem clip_target {k : ℕ} (m : ℕ) (j : Fin k) (p : ZPoly) :
    clip k m (targetEq j.val p) = targetEq j.val (trim m p) := by
  rw [targetEq,targetEq,← clip_embed k m p]
  simp [clip,trim,j.isLt]

namespace Equations
variable {d w k r : ℕ} (L : Equations d w k r)

/-- Choose strict scalar names and in-range monomials *before* compilation. -/
def clean (K : IntermediateField ℚ ℂ) [NumberField K] : Equations d w k r where
  names := L.names.map scalarCode
  places := L.places.map (List.map (intCode K))
  rel := trim d ∘ L.rel
  mul := trim (d+d) ∘ L.mul
  src := trim d ∘ L.src
  tgt := trim d ∘ L.tgt
  inv := trim d ∘ L.inv
  obj := eqCode K ∘ trim k ∘ L.obj
  unit := eqCode K ∘ trim k ∘ L.unit

theorem compile_clean {K : IntermediateField ℚ ℂ} [NumberField K]
    (h : K = genField (L.names.map decodeComplex)) :
    compile (L.clean K).raw = prepare (compile L.raw) := by
  subst K
  simp only [compile,raw,clean,target_list]
  simp only [prepare,PlaceNormalize.normalize,prune,baseField,objN,arrN,List.map_append,
    List.length_ofFn,List.map_ofFn,Function.comp_def,clip_embed,clip_target]
end Equations

section Coverage
variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
  {S : Finset (FinPlace K)} {D : Atlas (placeOpen K (products rows)).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] {d w k r : ℕ}
  {P : Coordinates D U A B d k} {L : Equations d w k r}

/-- Strictness can be arranged without changing the scheme, any coordinates,
or even the polynomials decoded from the input. -/
theorem Realizes.clean (H : Realizes L P) : Realizes (L.clean K) P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Equations.clean,List.map_map,Function.comp_def,scalarCode,decode_name] using H.field
  · simpa only [Equations.clean,List.map_map,Function.comp_def,integer_intCode] using H.places
  · simpa only [Equations.clean,Function.comp_def,decode_eqCode,decode_trim] using H.obj
  · simpa only [Equations.clean,Function.comp_def,decode_trim] using H.rel
  · simpa only [Equations.clean,Function.comp_apply,decode_trim] using H.src
  · simpa only [Equations.clean,Function.comp_apply,decode_trim] using H.tgt
  · simpa only [Equations.clean,Function.comp_apply,decode_eqCode,decode_trim] using H.unit
  · simpa only [Equations.clean,Function.comp_apply,decode_trim] using H.inv
  · simpa only [Equations.clean,Function.comp_apply,both,decode_trim] using H.mul

/-- Exact geometric criterion for admitting a checked finite word, relative
only to the ambient `Atlas` (in particular, étale projections and finite
diagonal). There are no hypotheses about the stack or about search. -/
theorem finite_input_iff (h : Presents S rows) (D : Atlas (placeOpen K (products rows)).toScheme) :
    (∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B) (d w k r : ℕ)
      (P : Coordinates D U A B d k) (L : Equations d w k r),
      Realizes L P ∧ Valid L.raw ∧ PlaceSyntax.parse (compile L.raw) = some (compile L.raw)) ↔
    IsAffine D.U ∧ LocallyOfFinitePresentation D.p := by
  constructor
  · rintro ⟨U,A,B,_,_,_,d,w,k,r,P,L,H,_,_⟩
    let := P.target
    let := P.base
    exact ⟨isAffine_of_isAffineHom P.u.hom,Active.ChartFiniteType.projection_lfp H.chart
      (coefficients_over H.chart) (ofEquations P.x P.objects _ H.obj)⟩
  · rintro ⟨_,_⟩
    obtain ⟨U,A,B,_,_,_,d,k,⟨P⟩⟩ := exists_coordinates D
    obtain ⟨w,r,L,H⟩ := P.exists_equations
    refine ⟨U,A,B,_,_,_,d,w,k,r,P,L.clean K,H.clean,⟨?_,?_⟩,?_⟩
    · simp only [Equations.raw,List.length_ofFn]
    · rw [L.compile_clean H.field]
      exact (H.prepared h).1
    · rw [L.compile_clean H.field]
      exact (H.prepared h).2
end Coverage

/-! ## An inverse test using only the submitted integer polynomials

`Presentation` classifies arrows and respects units and products, but does
not mention the candidate inverse. Instead of assuming `GroupoidLaws`, test
`(a * inv(a)) * a = a`. This avoids even the need to translate the unit
coefficients from the ring of integers into absolute arrow coordinates. -/
section Inverse

private def sandwich {S : Scheme.{0}} (D : Atlas S) : D.R ⟶ D.R :=
  D.join (D.join (𝟙 D.R) D.inv (by simp)) (𝟙 D.R) (by simp)

private theorem laws_iff_sandwich {S : Scheme.{0}} {D : Atlas S} {F : Target.{v,u} S}
    [∀ W : Over S, IsGroupoid (Value F W)] (M : Presentation F D) :
    GroupoidLaws D ↔ sandwich D = 𝟙 D.R := by
  constructor
  · intro h
    have e : D.join (𝟙 D.R) D.inv (by simp) = D.s ≫ D.unit := by
      simpa using GroupoidLaws.inverse (D := D) (𝟙 D.R)
    exact (Datum.join_congr (D := D) (h := by simp) (h' := by simp)
      (r := D.join (𝟙 D.R) D.inv (by simp)) (s := 𝟙 D.R)
      (r' := (𝟙 D.R) ≫ D.s ≫ D.unit) (by simpa using e) rfl).trans
      (GroupoidLaws.left (D := D) (𝟙 D.R))
  · intro h
    let x := (diagram D).src
    let y := (diagram D).tgt
    let q := D.join (𝟙 D.R) D.inv (by simp)
    let a := (M.code x x).symm ⟨q,by change q ≫ D.s = D.s; simp [q],
      by change q ≫ D.t = D.s; simp [q]⟩
    let b := (AtlasReduction.universal M).hom
    have ha : (M.code x x a).val = q := by simp only [a,Equiv.apply_symm_apply]
    have hb : (M.code x y b).val = 𝟙 D.R := by
      simp only [b,x,y,AtlasReduction.universal,asIso_hom,Equiv.apply_symm_apply]
    have hab : a ≫ b = b := by
      apply (M.code x y).injective
      apply Subtype.ext
      rw [M.comp]
      exact (Datum.join_congr (D := D)
        (h' := show q ≫ D.t = 𝟙 D.R ≫ D.s by simp [q]) ha hb).trans (h.trans hb.symm)
    have hid : a = 𝟙 _ := (cancel_mono b).mp (hab.trans (Category.id_comp b).symm)
    have eq : q = D.s ≫ D.unit := ha.symm.trans (by rw [hid]; exact M.unit x)
    apply (AtlasReduction.fromPresentation M).laws_of_ranges
    · unfold UnitRange
      rw [AtlasReduction.unit_square_map M]
    · unfold InverseRange
      rw [show D.join (𝟙 D.R) D.inv (by simp) = D.s ≫ D.unit from eq]
      rintro _ ⟨z,rfl⟩
      exact ⟨D.s z,rfl⟩

namespace Equations
variable {d w k r : ℕ} (L : Equations d w k r)

def compose (f g : Fin d → MvPolynomial (Fin d) ℤ) (j : Fin d) :=
  bind₁ (Sum.elim f g) (both d (L.mul j))

def triple := L.compose (L.compose X (decodePoly id d ∘ L.inv)) X

/-- A finite family of polynomial identities with finite integer polynomial
witnesses. No ring from a geometric interpretation occurs in the test. -/
def InverseTest : Prop := ∀ j : Fin d, ∃ c : Fin w → ZPoly,
  ∑ i, decodePoly id d (c i) * decodePoly id d (L.rel i) = L.triple j - X j

theorem inverseTest_iff : L.InverseTest ↔ ∀ j : Fin d,
    L.triple j - X j ∈ Ideal.span (Set.range (decodePoly id d ∘ L.rel)) := by
  simp only [InverseTest,Ideal.mem_span_range_iff_exists_fun,Function.comp_apply]
  constructor
  · intro h j
    obtain ⟨c,e⟩ := h j
    exact ⟨decodePoly id d ∘ c,e⟩
  · intro h j
    obtain ⟨c,e⟩ := h j
    choose z hz using fun i => surjective_decodePoly id d (Function.surjective_id (α := ℤ)) (c i)
    exact ⟨z,by simp only [hz,e]⟩
end Equations

/-- Rows of coefficients in the submitted arrow relations. Missing coefficients
are zero. This auxiliary witness is not part of the input of `run`. -/
abbrev Witness := List (List ZPoly)

private def checkTable (d w : ℕ) (rel mul inv : List ZPoly) (coeff : Witness) : Prop :=
  let table := fun j : Fin d => both d (mul[j.val]?.getD [])
  let rev := fun j : Fin d => decodePoly id d (inv[j.val]?.getD [])
  let prod := fun j => bind₁ (Sum.elim X rev) (table j)
  ∀ j : Fin d, ∑ i : Fin w,
    decodePoly id d ((coeff[j.val]?.getD [])[i.val]?.getD []) *
      decodePoly id d (rel[i.val]?.getD []) = bind₁ (Sum.elim prod X) (table j) - X j

def Verifies (z : Raw × Witness) : Prop :=
  let rel := z.1.2.1.1
  let mul := z.1.2.1.2
  checkTable mul.length rel.length rel mul z.1.2.2.2.1 z.2

private theorem split_eq (d : ℕ) : (finSumFinEquiv.symm : Fin (d+d) → Fin d ⊕ Fin d) =
    fun i => if h : i.val < d then Sum.inl ⟨i.val,h⟩ else Sum.inr ⟨i.val - d,by omega⟩ := by
  funext i
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  split
  · rw [finSumFinEquiv_apply_left]; rfl
  · rw [finSumFinEquiv_apply_right]; ext; simp; omega

/-- Total verification of a proposed polynomial witness, uniformly in all
arities. This does not claim a decision procedure for ideal membership. -/
theorem computable_verifies : ComputablePred Verifies := by
  apply computablePred_iff_computable_decide.mpr
  apply eff_iff_computable.mp
  eff_intro z
  simp only [Verifies,checkTable,both,split_eq]
  eff

theorem Equations.witness_iff {d w k r : ℕ} (L : Equations d w k r) :
    L.InverseTest ↔ ∃ c, Verifies (L.raw,c) := by
  simp only [Verifies,Equations.raw,List.length_ofFn]
  simp only [checkTable,List.getElem?_ofFn,Fin.isLt,dite_true,Fin.eta,Option.getD_some]
  constructor
  · intro h
    choose c hc using h
    refine ⟨List.ofFn fun j => List.ofFn (c j),?_⟩
    simp only [List.getElem?_ofFn,Fin.isLt,dite_true,Fin.eta,Option.getD_some]
    exact hc
  · rintro ⟨coeff,h⟩ j
    exact ⟨fun i => (coeff[j.val]?.getD [])[i.val]?.getD [],h j⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K] {rows : List (List (𝓞 K))}
  {S : Finset (FinPlace K)} {D : Atlas (placeOpen K (products rows)).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] {d w k r : ℕ}
  {P : Coordinates D U A B d k} {L : Equations d w k r}

private def Tracks (P : Coordinates D U A B d k) (f : Fin d → MvPolynomial (Fin d) ℤ)
    (a : D.R ⟶ D.R) : Prop := ∀ j, aeval P.y (f j) = coord P.a (P.a.inv ≫ a) (P.y j)

omit [NumberField K] in
private theorem coord_self (P : Coordinates D U A B d k) : coord P.a P.a.inv = RingHom.id A := by
  apply ZeroJoin.ring_ext
  rw [coord_spec, Iso.inv_hom_id]
  exact (Spec.map_id _).symm

omit [NumberField K] in
private theorem tracks_comp (H : Realizes L P) {f g} {a b : D.R ⟶ D.R}
    (hf : Tracks P f a) (hg : Tracks P g b) (hab : a ≫ D.t = b ≫ D.s) :
    Tracks P (L.compose f g) (D.join a b hab) := by
  intro j
  have e : (fun i => aeval P.y (Sum.elim f g i)) =
      Sum.elim (coord P.a (P.a.inv ≫ a) ∘ P.y) (coord P.a (P.a.inv ≫ b) ∘ P.y) := by
    funext i
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  rw [Equations.compose,aeval_bind₁,e,Atlas.pre_join,← H.join_coord]

omit [NumberField K] in
private theorem tracks_triple (H : Realizes L P) : Tracks P L.triple (sandwich D) := by
  have hx : Tracks P X (𝟙 D.R) := by
    intro j
    rw [aeval_X,Category.comp_id,coord_self]
    rfl
  have hi : Tracks P (decodePoly id d ∘ L.inv) D.inv := by
    intro j
    rw [Function.comp_apply,H.inv,coord_comp P.a P.a,coord_self]
    rfl
  exact tracks_comp H (tracks_comp H hx hi (by simp)) hx (by simp)

variable {F : Target.{v,u} (placeOpen K (products rows)).toScheme}
  [∀ W : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F W)]

omit [NumberField K] in
/-- With a classifier, *all* groupoid laws are equivalent to this test on
three lists of the input. In particular checking on geometric points is not
substituted for ideal membership. -/
theorem Realizes.laws_iff (H : Realizes L P) (M : Presentation F D) :
    GroupoidLaws D ↔ L.InverseTest := by
  let := P.target
  rw [laws_iff_sandwich M,L.inverseTest_iff,H.rel]
  simp only [RingHom.mem_ker,map_sub,sub_eq_zero,aeval_X]
  constructor
  · intro e j
    rw [tracks_triple H j,e,Category.comp_id,coord_self]
    rfl
  · intro e
    apply (cancel_epi P.a.inv).mp
    apply H.chart.arrow_ext (by simp [sandwich])
    intro j
    change coord P.a _ (P.y j) = coord P.a (P.a.inv ≫ 𝟙 _) (P.y j)
    rw [Category.comp_id,coord_self,← tracks_triple H j]
    exact e j

omit [NumberField K] in
theorem Realizes.laws_iff_witness (H : Realizes L P) (M : Presentation F D) :
    GroupoidLaws D ↔ ∃ c, Verifies (L.raw,c) := (H.laws_iff M).trans L.witness_iff

end Inverse

/-- For every set of places, choose rows, then for every affine atlas choose
one checked word *before* quantifying over the stack and the promise. The
arithmetic program runs directly on the compiled word. Inverse witnesses are
only used to justify the interpretation, not supplied to the program. -/
theorem presentation_enumeration {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : Finset (FinPlace K)) :
    ∃ (rows : List (List (𝓞 K))) (h : Presents S rows),
    ∀ (D : Atlas (placeOpen K (products rows)).toScheme)
      [IsAffine D.U] [LocallyOfFinitePresentation D.p],
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B) (d w k r : ℕ)
      (P : Coordinates D U A B d k) (L : Equations d w k r) (H : Realizes L P),
      Valid L.raw ∧ PlaceSyntax.parse (compile L.raw) = some (compile L.raw) ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ W : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F W)]
        (M : Presentation F D),
        (GroupoidLaws D ↔ ∃ z, Verifies (L.raw,z)) ∧
        ∀ (hz : ∃ z, Verifies (L.raw,z)),
          letI := P.target
          letI : GroupoidLaws D := (H.laws_iff_witness M).mpr hz
          CertificateCondition D h.generic ∨ EstimatedLift.{i} H.chart h.generic →
            ∃! l, PlaceBoundary.Answer program.{u,v} (compile L.raw) H.chart M h.generic l ∧
              ∀ z ∈ l, L.Printed K z := by
  obtain ⟨rows,h⟩ := PlaceInput.exists_presentation S
  refine ⟨rows,h,?_⟩
  intro D aff fp
  obtain ⟨U,A,B,_,_,_,d,w,k,r,P,L,H,valid,parse⟩ := (finite_input_iff h D).mpr ⟨aff,fp⟩
  refine ⟨U,A,B,_,_,_,d,w,k,r,P,L,H,valid,parse,?_⟩
  intro F stk grp M
  refine ⟨H.laws_iff_witness M,?_⟩
  intro hz
  let := P.target
  let : GroupoidLaws D := (H.laws_iff_witness M).mpr hz
  rw [((parse_some _ _).mp parse).1]
  intro hc
  obtain ⟨l,hl,hu⟩ := hc.elim (H.answer h M) (H.answer_of_lift h M)
  refine ⟨l,⟨hl,?_⟩,fun m hm => hu m hm.1⟩
  intro z hz
  obtain ⟨_,_,hZ,_⟩ := hl.sound z hz
  exact H.printed h hZ

end Positive.Whole.AtlasPresentation
end
