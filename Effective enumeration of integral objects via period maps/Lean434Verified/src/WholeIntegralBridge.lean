import WholeTheoremThree
import StackEquations
import CoverRefinement

/-!
# Definition 1.1 and Theorem 3.2: the printed words on the integral atlas

`Denotes` allows an existentially chosen integral descent datum. Here the same
word is tested on *any prescribed* integral datum: two realizations yield an
integral cross-isomorphism, and transport preserves the actual Galois record.
The quotient is by arrows on the generic fibre, not by equality of records.

The equivalences concern the unmodified `Positive.Whole.program`. Indexing
abstract classes and identifying generic objects are semantic properties,
not extra inputs or effective tests on `F`.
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
universe u v
namespace Positive.Whole
open Positive.Output
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison StackTransport StackEquations PlaceClasses PlaceDeep

open CategoryTheory.Limits in
/-- A frame on the second chart is determined by its restriction to the overlap.
For a test point without a chosen lift to the first chart, pull that chart back. -/
private theorem commonFrame_injective {S A B V : Scheme.{0}} {D : Atlas S}
    (a : A ⟶ S) [Etale a] [Surjective a] {b : B ⟶ S} {d : Datum D b} {c : V ⟶ S} :
    Function.Injective (commonFrame (e := d) (c := c) a) := by
  intro G H h
  apply Datum.Frame.ext
  intro W g x hx
  let p := pullback.fst (x ≫ b) a
  let i := pullback.lift (pullback.snd (x ≫ b) a) (p ≫ x)
    (show pullback.snd (x ≫ b) a ≫ a = (p ≫ x) ≫ b by
      rw [Category.assoc]; exact pullback.condition.symm)
  have hi : (p ≫ g) ≫ c = i ≫ pullback.fst a b ≫ a := by
    simp only [Category.assoc, hx, i, pullback.lift_fst_assoc]
    exact pullback.condition
  apply (cancel_epi p).mp
  rw [G.natural, H.natural]
  simpa only [commonFrame, i, pullback.lift_snd] using
    congrArg (fun F ↦ F.val (p ≫ g) i hi) h

section Integral
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Sp K ⟶ (placeOpen K s).toScheme}
  (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} {T : Chart D U A B d w k} {z : Word} {P Q : Descent D}

include hb

/-- Over the specified open of the ring of integers, a fibre arrow lifts to
an integral arrow even when the two integral covers differ. -/
theorem quotient_eq_iff_integral (P Q : Descent D) :
    Quotient.mk (crossSetoid D b) P = Quotient.mk (crossSetoid D b) Q ↔
      Nonempty (CrossIso P.datum Q.datum) := by
  rw [quotient_eq_iff]
  let ff := genericRestrictionFullyFaithful (D := D) b hb
  exact ⟨fun ⟨r⟩ ↦ ⟨ff.preimage (X := P) (Y := Q) r⟩, fun ⟨r⟩ ↦ ⟨r.baseChange b⟩⟩

/-- Fix the generic arrow, not just its existence. It has a unique integral lift
*and* a unique transported frame compatible on the common cover. The same word
records the transported frame, including the original Galois labels. -/
theorem lift_record_unique {E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E]
    (r : CrossIso (P.pull b).datum (Q.pull b).datum)
    (G : P.datum.Frame (affineMap K E ≫ b)) (hG : Records T z G.anchor G.galoisArrow) :
    ∃! a : CrossIso P.datum Q.datum × Q.datum.Frame (affineMap K E ≫ b),
      a.1.baseChange b = r ∧ commonFrame P.p a.2 = transferFrame a.1 G ∧
        Records T z a.2.anchor a.2.galoisArrow := by
  let ff := genericRestrictionFullyFaithful (D := D) b hb
  let f : CrossIso P.datum Q.datum := ff.preimage (X := P) (Y := Q) r
  have hf : f.baseChange b = r := ff.map_preimage (X := P) (Y := Q) r
  obtain ⟨H,hH⟩ := commonFrame_surjective (transferFrame f G)
  refine ⟨⟨f,H⟩,⟨hf,hH,?_⟩,?_⟩
  · have hx : H.anchor = G.anchor := (commonFrame_anchor P.p H).symm.trans
      (by rw [hH, transferFrame_anchor])
    have ha : H.galoisArrow = G.galoisArrow := by
      funext σ
      refine (commonFrame_transition P.p H _ (Datum.Frame.galois_over (b := b) σ)).symm.trans ?_
      rw [hH, transferFrame_transition]
      rfl
    change Records T z H.anchor H.galoisArrow
    rw [hx,ha]
    exact hG
  · rintro ⟨a,J⟩ ⟨ha,hJ,_⟩
    have he : a = f := ff.map_injective (X := P) (Y := Q) (ha.trans hf.symm)
    subst a
    exact Prod.ext rfl (commonFrame_injective P.p (hJ.trans hH.symm))

/-- A single word, not necessarily produced by the program, realizes exactly
one whole class if it is realized at all. In the forward direction the field,
anchor and every labelled arrow are recovered from the packet itself. -/
theorem framed_iff_quotient_eq (hP : Framed T b z P) (Q : Descent D) :
    Framed T b z Q ↔ Quotient.mk (crossSetoid D b) P = Quotient.mk (crossSetoid D b) Q := by
  obtain ⟨E,hE,le,gal,G,hG⟩ := hP
  let : Algebra K E := (IntermediateField.inclusion le).toRingHom.toAlgebra
  constructor
  · rintro ⟨E',hE',le',_,G',hG'⟩
    let : Algebra K E' := (IntermediateField.inclusion le').toRingHom.toAlgebra
    have he : E' = E := hG'.field.trans hG.field.symm
    subst E'
    obtain ⟨hx,ha⟩ := hG.unique hG' G.galoisArrow_t G'.galoisArrow_t
    obtain ⟨hf,hqc,hqs⟩ := generic_open_properties _ b hb
    obtain ⟨r,hs,ht,hr⟩ := cross_arrow G G' hf hx (congrFun ha)
    apply (quotient_eq_iff_integral hb P Q).mpr
    apply crossIso_extend (M := E) hf r hs ht
    intro W g i j hi hj
    exact cross_square_of_val G G' hx r hs ht hr g i j hi hj
  · intro h
    obtain ⟨r⟩ := (quotient_eq_iff D b P Q).mp h
    obtain ⟨⟨_,G'⟩,⟨_,_,hG'⟩,_⟩ := lift_record_unique hb (P := P) (Q := Q) r G hG
    exact ⟨E,hE,le,gal,G',hG'⟩

variable {F : Target.{v,u} (placeOpen K s).toScheme} {M : Presentation F D}

/-- A chosen identification on the generic fibre suffices: one need not
change the integral datum to read the given Galois word. -/
theorem denotes_iff_framed {Y : Value F (Over.mk b)}
    (j : P.pull b ≅ (overFibre M b).obj Y) :
    Denotes T M b z Y ↔ Framed T b z P := by
  constructor
  · rintro ⟨Q,hQ,⟨e⟩⟩
    exact (framed_iff_quotient_eq hb hQ P).mpr
      ((quotient_eq_iff D b Q P).mpr ⟨(e ≪≫ j.symm).hom⟩)
  · exact fun h ↦ ⟨P,h,⟨j⟩⟩

variable [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]

/-- The map from actual integral isomorphism classes to the atlas quotient.
It is the comparison over the base followed by the identity on representatives. -/
def integralClassEquiv (M : Presentation F D) :
    IntegralClasses F ≃ Quotient (crossSetoid D b) :=
  (baseClasses M).trans (Quotient.congrRight (r := isIsomorphicSetoid (Descent D))
    (r' := crossSetoid D b) fun P Q ↦
      (crossIsoEquivIso P Q).nonempty_congr.symm.trans
        ((quotient_eq_iff_integral hb P Q).symm.trans Quotient.eq))

/-- The class is independent of the chosen local lift of the integral object. -/
theorem integralClassEquiv_local {X : Value F (root (placeOpen K s).toScheme)}
    (L : Local M (Projection.original D) X) :
    integralClassEquiv hb M (classOf F X) = Quotient.mk (crossSetoid D b) L.obj := by
  have he : baseClasses M (classOf F X) = toSkeleton L.obj :=
    (Functor.mapSkeleton_obj_toSkeleton (overBase M) X).trans
      (toSkeleton_eq_toSkeleton_iff.mpr ⟨compareIso M _ L⟩)
  erw [integralClassEquiv, Equiv.trans_apply, he]
  rfl

/-- Incidence with an arbitrary generic object, including one with no integral
model. The integral object and its local presentation are both prescribed. -/
theorem denotes_iff_restriction_iso {X : Value F (root (placeOpen K s).toScheme)}
    (L : Local M (Projection.original D) X) (hL : Framed T b z L.obj)
    (Y : Value F (Over.mk b)) :
    Denotes T M b z Y ↔ Nonempty ((restrictStack F b).obj X ≅ Y) := by
  let j : (overFibre M b).obj ((restrictStack F b).obj X) ≅ L.obj.pull b :=
    (restrictionIso M b).app X ≪≫ (restrictionFunctor b).mapIso (compareIso M _ L)
  constructor
  · rintro ⟨Q,hQ,⟨e⟩⟩
    obtain ⟨r⟩ := (quotient_eq_iff D b L.obj Q).mp ((framed_iff_quotient_eq hb hL Q).mp hQ)
    exact ⟨(overFibre M b).preimageIso (j ≪≫ crossIsoEquivIso _ _ r ≪≫ e)⟩
  · rintro ⟨a⟩
    exact ⟨L.obj,hL,⟨j.symm ≪≫ (overFibre M b).mapIso a⟩⟩

variable {l : List Word}

/-- The exact-list contract is equivalent to a condition on the atlas alone.
The inverse implication recovers soundness, completeness, separation, absence
of duplicate words and the cardinality, without reference to any batch. -/
theorem exactList_iff_quotient :
    ExactList T M b l ↔ ∃! e : Quotient (crossSetoid D b) ≃ Fin l.length,
      ∀ P i, e (Quotient.mk _ P) = i ↔ Framed T b (l.get i) P := by
  let a := quotientImageEquiv b M
  constructor
  · intro h
    obtain ⟨g,hg⟩ := h.classes
    have he (P : Descent D) (i : Fin l.length) :
        (a.trans g) (Quotient.mk _ P) = i ↔ Framed T b (l.get i) P := by
      rw [Equiv.trans_apply, show a = quotientImageEquiv b M from rfl,
        quotientImageEquiv_mk, hg]
      exact denotes_iff_framed hb ((fibreComparison b M).app P).symm
    refine ⟨a.trans g,he,?_⟩
    intro e he'
    apply Equiv.ext
    intro q
    obtain ⟨P,rfl⟩ := Quotient.mk_surjective q
    exact (he' P _).mpr ((he P _).mp rfl)
  · rintro ⟨e,he,_⟩
    let g := a.symm.trans e
    have hg (Y : (restrictStack F b).EssImageSubcategory) (i : Fin l.length) :
        g (toSkeleton Y) = i ↔ Denotes T M b (l.get i) Y.obj := by
      obtain ⟨P,hP⟩ := Quotient.mk_surjective (a.symm (toSkeleton Y))
      obtain ⟨r⟩ := (quotientImageEquiv_iff_cross b M P Y (liftOf M _ Y.obj)).mp
        (a.eq_symm_apply.mp hP)
      rw [show g = a.symm.trans e from rfl, Equiv.trans_apply, ← hP, he]
      exact (denotes_iff_framed hb (P := P) (crossIsoEquivIso _ _ r)).symm
    have sound (i : Fin l.length) : ∃ Y, Denotes T M b (l.get i) Y := by
      let Y := (fromSkeleton _).obj (g.symm i)
      exact ⟨Y.obj, (hg Y i).mp (by rw [toSkeleton_fromSkeleton_obj, g.apply_symm_apply])⟩
    have sep (i j : Fin l.length) (Y Z : Value F (Over.mk b))
        (hy : Denotes T M b (l.get i) Y) (hz : Denotes T M b (l.get j) Z) :
        i = j ↔ Nonempty (Y ≅ Z) := by
      rw [← (hg ⟨Y,PlaceBoundary.denotes_eligible hy⟩ i).mpr hy,
        ← (hg ⟨Z,PlaceBoundary.denotes_eligible hz⟩ j).mpr hz,
        g.injective.eq_iff, toSkeleton_eq_toSkeleton_iff]
      exact (Functor.FullyFaithful.ofFullyFaithful (restrictStack F b).essImage.ι).isoEquiv.nonempty_congr
    refine ⟨List.nodup_iff_injective_get.mpr ?_,?_,?_,sep,⟨g,hg⟩,(Nat.card_eq_of_equiv_fin g).symm⟩
    · intro i j hij
      obtain ⟨Y,hy⟩ := sound i
      exact (sep i j Y Y hy (hij ▸ hy)).mpr ⟨Iso.refl _⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      exact sound i
    · intro Y
      constructor
      · intro hY
        let Z : (restrictStack F b).EssImageSubcategory := ⟨Y,hY⟩
        exact ⟨_,(hg Z _).mp rfl,fun i hi ↦ ((hg Z i).mpr hi).symm⟩
      · rintro ⟨_,hi,_⟩
        exact PlaceBoundary.denotes_eligible hi

/-- Including the actual reply suffices: the normal-form and count parts of
`Answer` are consequences, not hypotheses on the equivalence. -/
theorem program_answer_iff_quotient {c : Input} :
    PlaceBoundary.Answer program.{u,v} c T M b l ↔
      program.{u,v} c = Part.some (some l) ∧
      ∃! e : Quotient (crossSetoid D b) ≃ Fin l.length,
        ∀ P i, e (Quotient.mk _ P) = i ↔ Framed T b (l.get i) P := by
  constructor
  · intro a
    exact ⟨a.reply,(exactList_iff_quotient hb).mp a.toExactList⟩
  · rintro ⟨hl,he⟩
    have ex : ExactList T M b l := (exactList_iff_quotient hb).mpr he
    obtain ⟨fin,_,hc⟩ := exact_count (mem_answers.mpr hl) ex
    exact ⟨ex,hl,(run_success hl).1,fin,hc⟩

/-- The criterion on the actual integral stack. It quantifies over *all* local
lifts, and conversely testing these lifts suffices even for a descent datum
not given as the chosen presentation of any stack object. -/
theorem program_answer_iff_integral {c : Input} :
    PlaceBoundary.Answer program.{u,v} c T M b l ↔
      program.{u,v} c = Part.some (some l) ∧
      ∃! e : IntegralClasses F ≃ Fin l.length,
        ∀ X (L : Local M (Projection.original D) X) i,
          e (classOf F X) = i ↔ Framed T b (l.get i) L.obj := by
  rw [program_answer_iff_quotient hb]
  apply and_congr_right
  intro _
  let a := integralClassEquiv hb M
  constructor
  · rintro ⟨e,he,_⟩
    have h (X) (L : Local M (Projection.original D) X) (i) :
        (a.trans e) (classOf F X) = i ↔ Framed T b (l.get i) L.obj := by
      rw [Equiv.trans_apply, show a = integralClassEquiv hb M from rfl,
        integralClassEquiv_local hb L, he]
    refine ⟨a.trans e,h,?_⟩
    intro f hf
    apply Equiv.ext
    intro x
    obtain ⟨X,rfl⟩ := Quotient.mk_surjective x
    let L := liftOf M (Projection.original D) X
    exact (hf X L _).mpr ((h X L _).mp rfl)
  · rintro ⟨f,hf,_⟩
    have h (P : Descent D) (i) :
        (a.symm.trans f) (Quotient.mk _ P) = i ↔ Framed T b (l.get i) P := by
      obtain ⟨X,hX⟩ := Quotient.mk_surjective (a.symm (Quotient.mk _ P))
      let L := liftOf M (Projection.original D) X
      have hc : Quotient.mk (crossSetoid D b) L.obj = Quotient.mk _ P :=
        (integralClassEquiv_local hb L).symm.trans (a.eq_symm_apply.mp hX)
      rw [Equiv.trans_apply, ← hX, hf X L]
      exact ⟨fun hL ↦ (framed_iff_quotient_eq hb hL P).mpr hc,
        fun hP ↦ (framed_iff_quotient_eq hb hP L.obj).mpr hc.symm⟩
    refine ⟨a.symm.trans f,h,?_⟩
    intro e he
    apply Equiv.ext
    intro q
    obtain ⟨P,rfl⟩ := Quotient.mk_surjective q
    exact (he P _).mpr ((h P _).mp rfl)

end Integral

/-- Apply the bridge to *every* code for the given equations, with precisely
the interpretation and geometric promise of `program_of_condition`. The same
reply counts integral classes. The word at the index of any integral model
denotes exactly the generic objects isomorphic to its restriction. -/
theorem program_integral_of_condition :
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
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j ↦ readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j ↦ MvPolynomial.aeval T.l (unitCode j))
          (fun j ↦ MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j ↦ readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j ↦ readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      CertificateCondition D h.generic → ∃! l : List Word,
        program.{u,v} c = Part.some (some l) ∧
        count (answers program.{u,v}) c = Part.some (Nat.card (IntegralClasses F)) ∧
        ∃! e : IntegralClasses F ≃ Fin l.length,
          (∀ X (L : Local t.present (Projection.original D) X) i,
            e (classOf F X) = i ↔ Framed T h.generic (l.get i) L.obj) ∧
          ∀ X Y, Denotes T t.present h.generic (l.get (e (classOf F X))) Y ↔
            Nonempty ((restrictStack F h.generic).obj X ≅ Y) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE cond
  obtain ⟨l,a,_⟩ := program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep
    S h D F t U A B T hv H hq hE cond
  obtain ⟨hl,e,he,ue⟩ := (program_answer_iff_integral h.generic_over).mp a
  refine ⟨l,⟨hl,?_,e,⟨he,?_⟩,fun f hf ↦ ue f hf.1⟩,?_⟩
  · rw [a.computed, Nat.card_eq_of_equiv_fin e, a.count]
  · intro X Y
    let L := liftOf t.present (Projection.original D) X
    exact denotes_iff_restriction_iso h.generic_over L ((he X L _).mp rfl) Y
  · intro m hm
    exact Part.mem_unique (mem_answers.mpr hm.1) (mem_answers.mpr hl)

end Positive.Whole
end
