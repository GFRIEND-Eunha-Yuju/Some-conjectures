import PlaceInput
import StackUnits

/-! # Enumeration from place generators and equations of the original chart

All finite inputs precede the geometric interpretation. The map to the
integer spectrum fixes the coefficient algebra. Its presentation is rebuilt
from the submitted polynomials, so no section or separate relation oracle
is part of the data. The two identities used for unit and reversal are
identities in the supplied multiplication, independent of the target stack.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlacePresentation
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput
noncomputable section
set_option maxHeartbeats 16500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v

section Coefficients
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- The structure morphism determines the coefficient map on the chart. -/
@[instance_reducible] def coefficients : Algebra (𝓞 K) U :=
  (ZeroJoin.pull T.u (Iso.refl (Spec (CommRingCat.of (𝓞 K))))
    (D.p ≫ (placeOpen K s).ι)).toAlgebra

theorem coefficients_over :
    letI := coefficients T
    T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι := by
  let := coefficients T
  change T.u.hom ≫ Spec.map (CommRingCat.ofHom (ZeroJoin.pull T.u
    (Iso.refl (Spec (CommRingCat.of (𝓞 K)))) (D.p ≫ (placeOpen K s).ι))) = _
  rw [ZeroJoin.pull_spec]
  simp
end Coefficients

section Equations
variable {R U : Type} [CommRing R] [CommRing U] [Algebra R U] {k r : ℕ}
  (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)

include hl in
theorem eval_onto : Function.Surjective (MvPolynomial.aeval (R := R) l) := by
  have hr : Subring.closure (Set.range l) ≤ (MvPolynomial.aeval (R := R) l).toRingHom.range := by
    apply Subring.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨MvPolynomial.X j, MvPolynomial.aeval_X _ _⟩
  rw [hl] at hr
  intro u
  exact hr (show u ∈ (⊤ : Subring U) from trivial)

/-- No choice of polynomial lifts is needed as input. -/
def ofEquations (E : Fin r → MvPolynomial (Fin k) R)
    (hE : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := R) l)) :
    Algebra.Presentation R U (Fin k) (Fin r) where
  toGenerators := Algebra.Generators.ofSurjective l (eval_onto l hl)
  relation := E
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    exact hE
end Equations

section Operations
variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- Two finite families of ring identities. `e` and `i` give the coordinates
of the unit and inverse. `p` gives multiplication in target coordinates. -/
structure OperationEquations (e : Fin d → U) (i : Fin d → A)
    (p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U) : Prop where
  unit : ZeroJoin.pull T.u T.r D.unit ∘ T.P.val = e
  inverse : ZeroJoin.pull T.r T.r D.inv ∘ T.P.val = i
  multiply : T.JoinRep p
  square : ∀ j, MvPolynomial.eval₂ (RingHom.id U) (Sum.elim e e) (p j) = e j
  cancel : ∀ j, MvPolynomial.eval₂ (ZeroJoin.pull T.r T.u D.s) (Sum.elim T.P.val i) (p j) =
    ZeroJoin.pull T.r T.u D.s (e j)

private theorem coord_inv {X : Scheme.{0}} {R : Type} [CommRing R]
    (j : X ≅ Spec (CommRingCat.of R)) : coord j j.inv = RingHom.id R := by
  apply ZeroJoin.ring_ext
  rw [coord_spec, Iso.inv_hom_id]
  exact (Spec.map_id _).symm

variable {T} {e : Fin d → U} {i : Fin d → A}
  {p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U}

/-- Equality on the universal affine point detects the two range inclusions
without assuming reducedness of the atlas. -/
theorem OperationEquations.ranges (H : OperationEquations T e i p) :
    UnitRange D ∧ InverseRange D := by
  have hu : D.join D.unit D.unit (by simp) = D.unit := by
    apply (cancel_epi T.u.inv).mp
    rw [Atlas.pre_join]
    apply T.arrow_ext (by simp)
    intro j
    rw [T.join_value H.multiply, Category.assoc, D.unit_t, Category.comp_id, coord_inv]
    change MvPolynomial.eval₂ _ (Sum.elim (ZeroJoin.pull T.u T.r D.unit ∘ T.P.val)
      (ZeroJoin.pull T.u T.r D.unit ∘ T.P.val)) (p j) =
        (ZeroJoin.pull T.u T.r D.unit ∘ T.P.val) j
    rw [H.unit, H.square]
  have hi : D.join (𝟙 D.R) D.inv (by simp) = D.s ≫ D.unit := by
    apply (cancel_epi T.r.inv).mp
    rw [Atlas.pre_join]
    apply T.arrow_ext (by simp)
    intro j
    rw [T.join_value H.multiply, Category.comp_id, Category.assoc, D.inv_t, coord_inv,
      ← Category.assoc T.r.inv D.s D.unit, coord_comp T.u T.r, RingHom.comp_apply]
    change MvPolynomial.eval₂ (ZeroJoin.pull T.r T.u D.s)
      (Sum.elim T.P.val (ZeroJoin.pull T.r T.r D.inv ∘ T.P.val)) (p j) =
        ZeroJoin.pull T.r T.u D.s ((ZeroJoin.pull T.u T.r D.unit ∘ T.P.val) j)
    rw [H.unit, H.inverse, H.cancel]
  constructor
  · unfold UnitRange
    rw [hu]
  · unfold InverseRange
    rw [hi]
    rintro _ ⟨x, rfl⟩
    exact ⟨D.s x, rfl⟩

/-- Conversely a genuine groupoid satisfies the finite equations, evaluated
on the two universal affine points. -/
theorem OperationEquations.of_laws [GroupoidLaws D] (hp : T.JoinRep p) :
    OperationEquations T (ZeroJoin.pull T.u T.r D.unit ∘ T.P.val)
      (ZeroJoin.pull T.r T.r D.inv ∘ T.P.val) p := by
  refine ⟨rfl, rfl, hp, ?_, ?_⟩
  · intro j
    have hu : D.join D.unit D.unit (by simp) = D.unit := by
      refine Eq.trans ?_ (GroupoidLaws.left (D := D) D.unit)
      apply Datum.join_congr (D := D) _ rfl
      simp
    have hu' := congrArg (fun a => coord T.r (T.u.inv ≫ a) (T.P.val j)) hu
    rw [Atlas.pre_join, T.join_value hp, Category.assoc, D.unit_t, Category.comp_id, coord_inv] at hu'
    exact hu'
  · intro j
    have hi : D.join (𝟙 D.R) D.inv (by simp) = D.s ≫ D.unit := by
      simpa using GroupoidLaws.inverse (D := D) (𝟙 D.R)
    have hi' := congrArg (fun a => coord T.r (T.r.inv ≫ a) (T.P.val j)) hi
    rw [Atlas.pre_join, T.join_value hp, Category.comp_id, Category.assoc, D.inv_t, coord_inv,
      ← Category.assoc T.r.inv D.s D.unit, coord_comp T.u T.r, RingHom.comp_apply] at hi'
    exact hi'
end Operations

/-- Every legitimate chart admits all the finite polynomial inputs below.
Existence of a code is separate from effective enumeration given that code. -/
theorem exists_original_codes {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D] {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) :
    letI := coefficients T
    ∃ (r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
      (E : Fin r → MvPolynomial (Fin k) (𝓞 K)) (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K))
      (invCode : Fin d → ZeroJoin.Code),
      (fun j => readPoly T.l d (v j)) = T.P.relation ∧
      OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
        (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
        (fun j => readJoin T.l d (p j)) ∧
      T.SourceRep (fun j => readPoly T.l d (q j)) ∧
      Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l) := by
  let := coefficients T
  obtain ⟨v, p, q, hv, hp, hq⟩ := T.codes
  obtain ⟨z, hz⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
  have hz' : Set.range z.toList.get = (z : Set (MvPolynomial (Fin k) (𝓞 K))) := by
    ext x
    rw [Set.mem_range, ← List.mem_iff_get, Finset.mem_toList, Finset.mem_coe]
  choose unitCode hu using fun j => eval_onto (R := 𝓞 K) T.l T.generate
    (ZeroJoin.pull T.u T.r D.unit (T.P.val j))
  have hInv (j : Fin d) : ∃ c : ZeroJoin.Code, MvPolynomial.aeval T.P.val (readPoly T.l d c) =
      ZeroJoin.pull T.r T.r D.inv (T.P.val j) := by
    obtain ⟨a, ha⟩ := T.P.aeval_val_surjective (ZeroJoin.pull T.r T.r D.inv (T.P.val j))
    obtain ⟨b, hb⟩ := input_map_surjective (Fin d) T.l T.generate a
    obtain ⟨c, hc⟩ := surjective_unpack k d b
    exact ⟨c, by rw [readPoly, hc, hb, ha]⟩
  choose invCode hi using hInv
  refine ⟨_, v, p, q, z.toList.get, unitCode, invCode, hv, ?_, hq, by rw [hz', hz]⟩
  simp only [hu, hi]
  exact OperationEquations.of_laws hp

/-- One uniform computation for every interpretation of these finite equations.
The tests and the geometric termination condition are logical parameters. -/
theorem can_enumerate_equations :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      ALL (S : Finset (FinPlace K)) (h : Presents S rows)
        (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (he : GeometricIdempotent D) (hr : GeometricRegular D),
      letI : GroupoidLaws D := t.laws_of_equations he hr
      ALL (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      letI := coefficients T
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : Modification.CoversCurves T ∨ Active.ChartStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (rowIdeal (products rows) = ⨅ x ∈ S, x.asIdeal ∧
          (Set.range (placeOpen K (products rows)).ι)ᶜ = PlaceInput.point '' (S : Set (FinPlace K)) ∧
          t.yoneda.atlas = D ∧ Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
          CategoricalRows h.generic L ∧ AllCoverRows h.generic L ∧ AllFamilyRows h.generic L ∧
          (∀ Y : Value F (Over.mk h.generic), (restrictStack F h.generic).essImage Y ↔
            ∃! r : Row L, Occurs h.generic L ((overFibre t.present h.generic).obj Y) r) ∧
          (∀ Y Z : Value F (Over.mk h.generic), ∀ i j : Row L,
            Occurs h.generic L ((overFibre t.present h.generic).obj Y) i →
            Occurs h.generic L ((overFibre t.present h.generic).obj Z) j →
              (i = j ↔ Nonempty (Y ≅ Z))) ∧
          (∃ e : Skeleton (restrictStack F h.generic).EssImageSubcategory ≃ Row L,
            ∀ Y i, e (toSkeleton Y) = i ↔
              Occurs h.generic L ((overFibre t.present h.generic).obj Y.obj) i) ∧
          Finite (Skeleton (Value F (root (placeOpen K (products rows)).toScheme))) ∧
          Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) ∧
          Nat.card (Skeleton (Value F (root (placeOpen K (products rows)).toScheme))) =
            ∑ i, (L i).t ∧
          Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory) = ∑ i, (L i).t)
        (getE (products rows) ∧ₑ getE (Nat.card (Skeleton (Value F (root (placeOpen K (products rows)).toScheme)))) ∧ₑ
          getE (Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory)) ∧ₑ
          getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
          getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_places.{u,v}
  eff_intro K _ hK rows d w k r v p q E S h D F stk grp t he hr
  let : GroupoidLaws D := t.laws_of_equations he hr
  eff_intro U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv hp hq hE progress
  let Q := ofEquations T.l T.generate E hE
  eff_have gQ : getE Q.relation
  · eff_change getE E
    eff
  eff_obtain a z m g L result (out) := run K rows S h d w k D U A B T (coefficients_over T)
    v p q hv hp hq r Q rfl progress
  all_goals try eff
  obtain ⟨hc,hb,_,cat,cov,fam,_⟩ := result
  have tab := StackTransport.table cat F t
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · rw [tab.2.2.2.2.2.1,tab.2.2.2.2.2.2]
    eff_have gs : getE (products rows)
    · eff_apply can_products K rows <;> eff
    eff_have num : getE (∑ i, (L i).t)
    · eff_apply can_count_rows K (products rows) d w k D U A B T m L <;> eff
    eff
  exact ⟨h.intersection, h.complement, t.recover, hc, hb, cat, cov, fam, tab⟩

/-- Version with the original unit, inverse and multiplication supplied by
polynomial coordinates. No groupoid laws or geometric images of these maps
are supplied separately. All effective parameters precede `S` and the stack. -/
theorem can_enumerate_original :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      ALL (S : Finset (FinPlace K)) (h : Presents S rows)
        (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      letI := coefficients T
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ALL (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : Modification.CoversCurves T ∨ Active.ChartStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (rowIdeal (products rows) = ⨅ x ∈ S, x.asIdeal ∧
          (Set.range (placeOpen K (products rows)).ι)ᶜ = PlaceInput.point '' (S : Set (FinPlace K)) ∧
          t.yoneda.atlas = D ∧ Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
          CategoricalRows h.generic L ∧ AllCoverRows h.generic L ∧ AllFamilyRows h.generic L ∧
          (∀ Y : Value F (Over.mk h.generic), (restrictStack F h.generic).essImage Y ↔
            ∃! r : Row L, Occurs h.generic L ((overFibre t.present h.generic).obj Y) r) ∧
          (∀ Y Z : Value F (Over.mk h.generic), ∀ i j : Row L,
            Occurs h.generic L ((overFibre t.present h.generic).obj Y) i →
            Occurs h.generic L ((overFibre t.present h.generic).obj Z) j →
              (i = j ↔ Nonempty (Y ≅ Z))) ∧
          (∃ e : Skeleton (restrictStack F h.generic).EssImageSubcategory ≃ Row L,
            ∀ Y i, e (toSkeleton Y) = i ↔
              Occurs h.generic L ((overFibre t.present h.generic).obj Y.obj) i) ∧
          Finite (Skeleton (Value F (root (placeOpen K (products rows)).toScheme))) ∧
          Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) ∧
          Nat.card (Skeleton (Value F (root (placeOpen K (products rows)).toScheme))) =
            ∑ i, (L i).t ∧
          Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory) = ∑ i, (L i).t)
        (getE (products rows) ∧ₑ getE (Nat.card (Skeleton (Value F (root (placeOpen K (products rows)).toScheme)))) ∧ₑ
          getE (Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory)) ∧ₑ
          getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
          getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_equations.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE progress
  obtain ⟨he, hr⟩ := equations_of_laws D
  eff_apply run K rows d w k r v p q E S h D F t he hr U A B T hv H.multiply hq hE progress
  all_goals eff

#print axioms exists_original_codes
#print axioms OperationEquations.ranges
#print axioms can_enumerate_original
#print axioms can_enumerate_equations
end
end Positive.Output.PlacePresentation
