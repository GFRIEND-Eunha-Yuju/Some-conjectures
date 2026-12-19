import PlacePresentation
import PlaceFiber

/-! # Effective rows for the integral objects of the presented stack at one place

The chosen embedding is used only in the proof of termination.  Each row classifies
an object of the integral value category up to isomorphism.  Its generic incidence
is computed by the same table, via the actual restriction functor of the stack.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceClasses
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation
noncomputable section
set_option maxHeartbeats 16500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v

section Quotient
variable {S : Scheme.{0}} (F : Target.{v,u} S)

/-- Isomorphism classes of actual objects of the stack on the integral base. -/
abbrev IntegralClasses := Quotient (isIsomorphicSetoid (Value F (root S)))

abbrev classOf (X : Value F (root S)) : IntegralClasses F := Quotient.mk _ X

theorem classOf_eq_iff (X Y : Value F (root S)) :
    classOf F X = classOf F Y ↔ Nonempty (X ≅ Y) := Quotient.eq
end Quotient

section Rows
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {F : Target.{v,u} (placeOpen K s).toScheme}
  [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
  (M : Presentation F D) {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D} (h : CategoricalRows b L)

/-- The integral row labelling comes from comparison over the base. -/
def rowEquiv : IntegralClasses F ≃ Row L :=
  (baseClasses M).trans h.2.2.2.1.choose

theorem rowEquiv_spec (X : Value F (root (placeOpen K s).toScheme)) (r : Row L) :
    rowEquiv M h (classOf F X) = r ↔ Represents L b ((overBase M).obj X) r := by
  change h.2.2.2.1.choose ((overBase M).mapSkeleton.obj (toSkeleton X)) = r ↔ _
  rw [Functor.mapSkeleton_obj_toSkeleton, h.2.2.2.1.choose_spec]

/-- A generic object occurs in the row of `X` exactly when it is isomorphic in
`F` to the restriction of `X`. This applies even to a generic object without a model. -/
theorem occurs_iff_iso (X : Value F (root (placeOpen K s).toScheme))
    (Y : Value F (Over.mk b)) :
    Occurs b L ((overFibre M b).obj Y) (rowEquiv M h (classOf F X)) ↔
      Nonempty ((restrictStack F b).obj X ≅ Y) := by
  have hx := (rowEquiv_spec M h X _).mp rfl
  have i := ((restrictionIso M b).app X).symm
  constructor
  · intro hy
    exact (same_row_iff M h (Y := (restrictStack F b).obj X)
      ⟨(overBase M).obj X, ⟨i⟩, hx⟩ hy).mp rfl
  · rintro ⟨j⟩
    exact ⟨(overBase M).obj X, ⟨i ≪≫ (overFibre M b).mapIso j⟩, hx⟩

theorem rowEquiv_restrict (X : Value F (root (placeOpen K s).toScheme)) (r : Row L) :
    rowEquiv M h (classOf F X) = r ↔
      Occurs b L ((overFibre M b).obj ((restrictStack F b).obj X)) r := by
  have hx := (occurs_iff_iso M h X ((restrictStack F b).obj X)).mpr ⟨Iso.refl _⟩
  exact ⟨fun e ↦ e ▸ hx, fun hr ↦ (same_row_iff M h hx hr).mpr ⟨Iso.refl _⟩⟩

/-- Every row has an actual integral representative. This is a logical choice
of representative, while the effective output is the finite batch data. -/
def model (r : Row L) : Value F (root (placeOpen K s).toScheme) :=
  ((rowEquiv M h).symm r).out

theorem model_class (r : Row L) : classOf F (model M h r) = (rowEquiv M h).symm r :=
  Quotient.out_eq _

theorem model_row (r : Row L) : rowEquiv M h (classOf F (model M h r)) = r := by
  rw [model_class, Equiv.apply_symm_apply]

theorem model_iff (X : Value F (root (placeOpen K s).toScheme)) (r : Row L) :
    Represents L b ((overBase M).obj X) r ↔ Nonempty (X ≅ model M h r) := by
  rw [← rowEquiv_spec M h, ← classOf_eq_iff, model_class, Equiv.eq_symm_apply]

theorem model_generic_iff (Y : Value F (Over.mk b)) (r : Row L) :
    Occurs b L ((overFibre M b).obj Y) r ↔ Nonempty ((restrictStack F b).obj (model M h r) ≅ Y) := by
  rw [← occurs_iff_iso M h, model_row]

/-- The two incidence tests use the same isomorphism classes of integral objects. -/
structure IntegralTable (M : Presentation F D)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme) (L : Fin m → Batch D) : Prop where
  classes : ∃ e : IntegralClasses F ≃ Row L,
    (∀ X r, e (classOf F X) = r ↔ Represents L b ((overBase M).obj X) r) ∧
    (∀ X r, e (classOf F X) = r ↔
      Occurs b L ((overFibre M b).obj ((restrictStack F b).obj X)) r)
  models : ∃ X : Row L → Value F (root (placeOpen K s).toScheme),
    (∀ Y r, Represents L b ((overBase M).obj Y) r ↔ Nonempty (Y ≅ X r)) ∧
    (∀ Y r, Occurs b L ((overFibre M b).obj Y) r ↔ Nonempty ((restrictStack F b).obj (X r) ≅ Y))
  unique : ∀ X, ∃! r : Row L, Represents L b ((overBase M).obj X) r
  separates : ∀ X Y i j, Represents L b ((overBase M).obj X) i →
    Represents L b ((overBase M).obj Y) j → (i = j ↔ Nonempty (X ≅ Y))
  finite : Finite (IntegralClasses F)
  count : Nat.card (IntegralClasses F) = ∑ i, (L i).t

include h in
theorem integralTable : IntegralTable M b L := by
  refine ⟨⟨rowEquiv M h, rowEquiv_spec M h, rowEquiv_restrict M h⟩,
    ⟨model M h, model_iff M h, model_generic_iff M h⟩, ?_, ?_,
    (row_counts M h).1, (row_counts M h).2.2.1⟩
  · intro X
    exact ⟨_, (rowEquiv_spec M h X _).mp rfl, fun r hr ↦ ((rowEquiv_spec M h X r).mpr hr).symm⟩
  · intro X Y i j hi hj
    rw [← (rowEquiv_spec M h X i).mpr hi, ← (rowEquiv_spec M h Y j).mpr hj,
      (rowEquiv M h).injective.eq_iff, classOf_eq_iff]
end Rows

/-- Fixed-embedding version of the geometric equation input. The chart presentation
and the generic map are reconstructed from the effective data. -/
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
        (_ : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic)),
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
  have run := PlaceFiber.can_enumerate_generic
  eff_intro K _ hK rows d w k r v p q E S h D F stk grp t he hr
  let : GroupoidLaws D := t.laws_of_equations he hr
  eff_intro U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv hp hq hE progress
  let Q := ofEquations T.l T.generate E hE
  eff_have gQ : getE Q.relation
  · eff_change getE E
    eff
  eff_have gs : getE (products rows)
  · eff_apply can_products K rows <;> eff
  eff_obtain a z m g L result (out) := run K (products rows) d w k D U A B T h.generic
    (coefficients_over T) h.generic_over h.nonzero v p q hv hp hq r Q rfl progress
  all_goals try eff
  obtain ⟨hc,hb,exactRows⟩ := result
  have cat := exactRows.categorical h.generic_over
  have fam := CoverFamilies.familyRows_of_complete g h.generic_over hc hb
  have tab := StackTransport.table cat F t
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · rw [tab.2.2.2.2.2.1,tab.2.2.2.2.2.2]
    eff_have num : getE (∑ i, (L i).t)
    · eff_apply can_count_rows K (products rows) d w k D U A B T m L <;> eff
    eff
  exact ⟨h.intersection, h.complement, t.recover, hc, hb, cat, cat.coverRows, fam, tab⟩

/-- The two finite operation identities recover the laws on the given atlas.
The final proof parameter concerns just the specified complex embedding. -/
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
        (_ : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic)),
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
  have run := PlaceClasses.can_enumerate_equations.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE progress
  obtain ⟨he, hr⟩ := equations_of_laws D
  eff_apply run K rows d w k r v p q E S h D F t he hr U A B T hv H.multiply hq hE progress
  all_goals eff

/-- The same computation with an explicit quotient of the integral value category,
its row equivalence, and compatibility with the actual restriction of objects. -/
theorem can_enumerate_classes :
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
        (_ : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic)),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (rowIdeal (products rows) = ⨅ x ∈ S, x.asIdeal ∧
          (Set.range (placeOpen K (products rows)).ι)ᶜ = PlaceInput.point '' (S : Set (FinPlace K)) ∧
          t.yoneda.atlas = D ∧ Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
          CategoricalRows h.generic L ∧ AllCoverRows h.generic L ∧ AllFamilyRows h.generic L ∧
          IntegralTable t.present h.generic L ∧
          (∀ Y : Value F (Over.mk h.generic), (restrictStack F h.generic).essImage Y ↔
            ∃! r : Row L, Occurs h.generic L ((overFibre t.present h.generic).obj Y) r) ∧
          (∀ Y Z : Value F (Over.mk h.generic), ∀ i j : Row L,
            Occurs h.generic L ((overFibre t.present h.generic).obj Y) i →
            Occurs h.generic L ((overFibre t.present h.generic).obj Z) j →
              (i = j ↔ Nonempty (Y ≅ Z))) ∧
          (∃ e : Skeleton (restrictStack F h.generic).EssImageSubcategory ≃ Row L,
            ∀ Y i, e (toSkeleton Y) = i ↔
              Occurs h.generic L ((overFibre t.present h.generic).obj Y.obj) i) ∧
          Finite (IntegralClasses F) ∧
          Finite (Skeleton (restrictStack F h.generic).EssImageSubcategory) ∧
          Nat.card (IntegralClasses F) =
            ∑ i, (L i).t ∧
          Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory) = ∑ i, (L i).t)
        (getE (products rows) ∧ₑ getE (Nat.card (IntegralClasses F)) ∧ₑ
          getE (Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory)) ∧ₑ
          getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
          getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := PlaceClasses.can_enumerate_original.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE progress
  eff_obtain a z m g L result (out) := run K rows d w k r v p q E unitCode invCode
    S h D F t U A B T hv H hq hE progress
  all_goals try eff
  obtain ⟨hi,ho,ha,hc,hb,cat,cov,fam,tab⟩ := result
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_apply out
  exact ⟨hi, ho, ha, hc, hb, cat, cov, fam, integralTable t.present cat, tab⟩

#print axioms rowEquiv_spec
#print axioms occurs_iff_iso
#print axioms model_generic_iff
#print axioms integralTable
#print axioms Positive.Output.PlaceClasses.can_enumerate_equations
#print axioms Positive.Output.PlaceClasses.can_enumerate_original
#print axioms Positive.Output.PlaceClasses.can_enumerate_classes

end
end Positive.Output.PlaceClasses
