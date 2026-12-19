import WholeTheoremThree

/-!
# The original presentation suffices for the arithmetic interpretation

Pull the identity of the arrow scheme back through the given classifier.  This
recovers the universal isomorphism, all the affine/geometric tests, and then
*the same* classifier.  The unit square in the polynomial input follows from
composition of identities, without assuming groupoid laws on the raw atlas.
The inverse check is separate: `Presentation` does not specify `D.inv`.
The submitted arrow relations need only generate the defining ideal; the
auxiliary chart may use a different list, even of a different length.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v
namespace Positive.Whole.AtlasReduction
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep

section Native
open CategoryTheory.Limits
variable {S : Scheme.{0}} {D : Atlas S} {F : Target.{v,u} S}
  (M : Presentation F D)

include M in
/-- Equality of scheme maps, even for a nonreduced chart. No laws on `D` are assumed. -/
theorem unit_square_map : D.join D.unit D.unit (by simp) = D.unit := by
  let x := 𝟙 (Over.mk D.p)
  have hu : (M.code x x (𝟙 _)).val = D.unit :=
    (M.unit x).trans (Category.id_comp D.unit)
  exact (Datum.join_congr (D := D) hu.symm hu.symm).trans
    ((M.comp x x x (𝟙 _) (𝟙 _)).symm.trans (by rw [Category.id_comp]; exact hu))

variable [∀ W : Over S, IsGroupoid (Value F W)]

/-- The section on `R` is forced by the arrow with underlying map `𝟙 R`. -/
def universal : (res F (diagram D).src).obj M.A ≅ (res F (diagram D).tgt).obj M.A :=
  asIso ((M.code (diagram D).src (diagram D).tgt).symm
    ⟨𝟙 D.R, Category.id_comp _, Category.id_comp _⟩)

variable {W : Over S} {x y z : W ⟶ (diagram D).chart}

/-- Naturality of the given classifier computes evaluation on every test scheme. -/
theorem code_evaluate (r : (diagram D).Fibre x y) :
    M.code x y (evaluate (universal M) x y r).hom = r := by
  apply Subtype.ext
  refine (M.pre (diagram D).src (diagram D).tgt (universal M).hom
    (Diagram.base r) x y (Diagram.base_src r) (Diagram.base_tgt r)).trans ?_
  rw [universal, asIso_hom, Equiv.apply_symm_apply]
  exact Category.comp_id r.val

theorem evaluation_bijective (x y : W ⟶ (diagram D).chart) :
    Function.Bijective (evaluate (universal M) x y) := by
  constructor
  · intro r s h
    exact (code_evaluate M r).symm.trans
      ((congrArg (fun a => M.code x y a.hom) h).trans (code_evaluate M s))
  · intro a
    refine ⟨M.code x y a.hom, Iso.ext ((M.code x y).injective ?_)⟩
    exact code_evaluate M _

/-- Composition is recovered on arbitrary fibres, not only on geometric points. -/
theorem evaluate_join (r : (diagram D).Fibre x y) (s : (diagram D).Fibre y z) :
    evaluate (universal M) x z (joinAt D r s) =
      evaluate (universal M) x y r ≪≫ evaluate (universal M) y z s := by
  apply Iso.ext
  apply (M.code x z).injective
  rw [code_evaluate, Iso.trans_hom]
  apply Subtype.ext
  rw [M.comp]
  exact Datum.join_congr (D := D) (congrArg Subtype.val (code_evaluate M r)).symm
    (congrArg Subtype.val (code_evaluate M s)).symm

theorem geometric_composition : GeometricComposition (D := D) (universal M) := by
  intro Ω _ _ u
  let j := leg (diagram D).pairs u
  let r := Diagram.pre (diagram D).lhs j _ _ rfl rfl
  let s := Diagram.pre (diagram D).rhs j _ _ rfl rfl
  refine Eq.trans ?_ (evaluate_join M r s)
  apply congrArg (evaluate (universal M) _ _)
  apply Subtype.ext
  change u ≫ D.mul = D.join (u ≫ pullback.fst D.t D.s) (u ≫ pullback.snd D.t D.s) _
  rw [← Atlas.pre_join D u (pullback.fst D.t D.s) (pullback.snd D.t D.s) pullback.condition,
    Atlas.join, pullback.lift_fst_snd]
  exact congrArg (u ≫ ·) (Category.id_comp D.mul).symm

/-- Neither a supplementary set of tests nor a second atlas is required. -/
def fromPresentation : Tests F D where
  family := M.A
  arrow := universal M
  separate := fun _ _ _ _ x y => (evaluation_bijective M x y).1
  liftIso := by
    intro T _ x y a
    obtain ⟨r, rfl⟩ := (evaluation_bijective M x y).2 a
    exact ⟨T.left.affineCover, fun i => ⟨_, eval_pre (universal M) x y r _ _ _ rfl rfl⟩⟩
  multiply := geometric_composition M
  liftObj := by
    intro T _ X t
    obtain ⟨V,p,he,hs,x,hx⟩ := M.localLift X
    exact ⟨V,p,he,p.left.surjective t,x,hx⟩

/-- The round trip preserves the classifier itself, not just the number of classes. -/
theorem present_fromPresentation [F.IsStack (Scheme.etaleTopology.over S)] [GroupoidLaws D] :
    (fromPresentation M).present = M := by
  have hc : @(fromPresentation M).present.code = @M.code := by
    funext W x y
    apply Equiv.ext
    intro a
    let P := (fromPresentation M).yoneda
    change P.classify x y (asIso a) = M.code x y a
    refine (code_evaluate M (P.classify x y (asIso a))).symm.trans ?_
    exact congrArg (fun i => M.code x y i.hom) (P.evaluate_classify x y (asIso a))
  exact (Presentation.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq hc⟩

end Native

section Coordinates
variable {S : Scheme.{0}} {D : Atlas S} {F : Target.{v,u} S}
  (M : Presentation F D) {U A B : Type} [CommRing U] [CommRing A] [CommRing B]
  [Algebra U A] {d w k : ℕ} {T : Chart D U A B d w k}
  {e : Fin d → U} {i : Fin d → A} {p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U}

include M in
/-- On the universal affine point of `U`, the unit coordinates and composition
already force the square equation. No inverse or cancellation is used here. -/
theorem unit_square (he : ZeroJoin.pull T.u T.r D.unit ∘ T.P.val = e)
    (hp : T.JoinRep p) (j : Fin d) :
    MvPolynomial.eval₂ (RingHom.id U) (Sum.elim e e) (p j) = e j := by
  subst e
  have hi : coord T.u T.u.inv = RingHom.id U := by
    apply ZeroJoin.ring_ext
    rw [coord_spec, Iso.inv_hom_id]
    exact (Spec.map_id _).symm
  have h := congrArg (fun a => coord T.r (T.u.inv ≫ a) (T.P.val j)) (unit_square_map M)
  rw [Atlas.pre_join, T.join_value hp, Category.assoc, D.unit_t, Category.comp_id, hi] at h
  exact h

/-- The three coordinate meanings and just the right inverse test. -/
structure Coordinates (T : Chart D U A B d w k) (e : Fin d → U) (i : Fin d → A)
    (p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U) : Prop where
  unit : ZeroJoin.pull T.u T.r D.unit ∘ T.P.val = e
  inverse : ZeroJoin.pull T.r T.r D.inv ∘ T.P.val = i
  multiply : T.JoinRep p
  cancel : ∀ j, MvPolynomial.eval₂ (ZeroJoin.pull T.r T.u D.s) (Sum.elim T.P.val i) (p j) =
    ZeroJoin.pull T.r T.u D.s (e j)

include M in
theorem operations_iff : OperationEquations T e i p ↔ Coordinates T e i p :=
  ⟨fun H => ⟨H.unit, H.inverse, H.multiply, H.cancel⟩,
   fun H => ⟨H.unit, H.inverse, H.multiply, unit_square M H.unit H.multiply, H.cancel⟩⟩

include M in
/-- In particular the native interpretation does not require an extra law instance. -/
theorem laws [∀ W : Over S, IsGroupoid (Value F W)] (H : Coordinates T e i p) :
    GroupoidLaws D := by
  have hr := ((operations_iff M).mpr H).ranges
  exact (fromPresentation M).laws_of_ranges hr.1 hr.2
end Coordinates

section Relations
variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w w' k : ℕ}

/-- Put the input relations on the chart without changing the actual generators,
coordinate maps, multiplication or even the chosen polynomial lifts. -/
def withRelations {S : Scheme.{0}} {D : Atlas S} (T : Chart D U A B d w' k)
    (f : Fin w → MvPolynomial (Fin d) U)
    (hf : Ideal.span (Set.range f) = Ideal.span (Set.range T.P.relation)) :
    Chart D U A B d w k where
  u := T.u
  r := T.r
  b := T.b
  target := T.target
  P := { toGenerators := T.P.toGenerators
         relation := f
         span_range_relation_eq_ker := hf.trans T.P.span_range_relation_eq_ker }
  l := T.l
  generate := T.generate

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {F : Target.{v,u} (placeOpen K s).toScheme}
  {T : Chart D U A B d w' k} {f : Fin w → MvPolynomial (Fin d) U}
  {hf : Ideal.span (Set.range f) = Ideal.span (Set.range T.P.relation)}
  {M : Presentation F D} {b : Sp K ⟶ (placeOpen K s).toScheme}
  {g : Input →. Reply} {c : Input} {l : List Word}

/-- `Denotes` reads exactly the same Galois records. The list, the input word
and the stack comparison do not undergo any transport. -/
theorem answer_withRelations :
    PlaceBoundary.Answer g c (withRelations T f hf) M b l ↔ PlaceBoundary.Answer g c T M b l := by
  constructor <;> intro a <;>
    exact ⟨⟨a.distinct, a.sound, a.complete, a.separates, a.classes, a.count⟩,
      a.reply, a.normal, a.finite, a.computed⟩
end Relations

/-- The semantic formulation of §3.2. The input relation list has length `w`;
no agreement of lengths with the auxiliary presentation of the algebra is needed. -/
def EnumeratesPresentations (g : Input →. Reply) : Prop :=
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (M : Presentation F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (w' : ℕ) (T : Chart D U A B d w' k),
      letI := coefficients T
      ∀ (_ : Ideal.span (Set.range (fun j => readPoly T.l d (v j))) =
          Ideal.span (Set.range T.P.relation))
        (H : Coordinates T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := laws M H
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      CertificateCondition D h.generic → ∃! l, PlaceBoundary.Answer g c T M h.generic l

/-- Equivalence for every candidate program rules out losing an interpretation
by replacing the tests. The reverse direction keeps the original code `c`. -/
theorem enumerates_iff (g : Input →. Reply) :
    EnumeratesPresentations.{u,v} g ↔ EnumeratesWithCertificates.{u,v} g := by
  constructor
  · intro run c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
    let := coefficients T
    intro hv H
    let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    intro hq hE cond
    exact run c K rows d w k r v p q E unitCode invCode rep S h D F t.present U A B w T
      (by rw [hv]) ((operations_iff t.present).mp H) hq hE cond
  · intro run c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp M U A B _ _ _ _ w' T
    let := coefficients T
    intro hv H
    let : GroupoidLaws D := laws M H
    intro hq hE cond
    let T' := withRelations T (fun j => readPoly T.l d (v j)) hv
    have L := (operations_iff M).mpr H
    have result := run c K rows d w k r v p q E unitCode invCode rep S h D F
      (fromPresentation M) U A B T' rfl ⟨L.unit, L.inverse, L.multiply, L.square, L.cancel⟩
      hq hE cond
    rw [present_fromPresentation M] at result
    simpa only [T', answer_withRelations] using result

/-- The original partial recursive program, with the same certificate promise,
returns the unique exact list interpreted by the given `M` and `T`. -/
theorem program_of_presentation : EnumeratesPresentations.{u,v} program.{u,v} :=
  (enumerates_iff _).mpr program_of_condition

end Positive.Whole.AtlasReduction
end
