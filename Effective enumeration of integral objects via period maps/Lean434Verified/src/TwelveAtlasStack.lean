import TwelvePeriodStack

/-!
# The actual Čech atlas behind the twelve stack classes

This file makes the comparison used in Example 5.2 explicit.  A geometric
stack pair is read on a genuine affine faithfully-flat étale refinement, its
transition is a concrete `μ₂`-valued Čech cocycle, and effective descent turns
that cocycle into a finite étale Kummer chart.  The quotient of these actual
stack pairs is compared with the quotient of scheme presentations, and the
comparison is used to recover the twelve effective representatives.

The result is deliberately stated for the affine-test stack groupoid already
constructed in `TwelveStack`.  It records the actual Čech and finite étale
content without claiming a separate formalization of the whole large DM stack.
-/

noncomputable section

namespace Q478.Twelve.TwelveAtlasStack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits QuadraticAlgebra
open Q478.Twelve.TwelveStack
open Q478.Twelve.TwelveDescent
open Q478.Twelve.KummerCover
open Q478.Twelve.TorsorAtlas
open Q478.Twelve.TorsorDescent
open Positive.Output.CoverFamilies (Family total)
open scoped TensorProduct

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

local notation "R" => DyadicInt

/-- The stack class attached to a genuine scheme presentation. -/
def stackClassOf (P : TwelveDescent.Presentation) : TwelveStack.StackClasses :=
  TwelveStack.descentEquiv.symm (TwelveDescent.classOf P)

/-- Equality of stack classes is exactly equality of the scheme-presentation classes. -/
theorem stackClassOf_eq_iff (P Q : TwelveDescent.Presentation) :
    stackClassOf P = stackClassOf Q ↔ TwelveDescent.Same P Q := by
  constructor
  · intro h
    have hc : TwelveDescent.classOf P = TwelveDescent.classOf Q := by
      simpa [stackClassOf] using congrArg TwelveStack.descentEquiv h
    exact (TwelveDescent.classOf_iff P Q).mp hc
  · intro h
    change TwelveStack.descentEquiv.symm (TwelveDescent.classOf P) =
      TwelveStack.descentEquiv.symm (TwelveDescent.classOf Q)
    exact congrArg TwelveStack.descentEquiv.symm
      ((TwelveDescent.classOf_iff P Q).mpr h)

/-- The same comparison written with the actual Cech class on the right. -/
theorem stackClassOf_eq_stackClass_iff (P : TwelveDescent.Presentation)
    (X : TwelveStack.StackPair) :
    stackClassOf P = TwelveStack.stackClass X ↔
      TwelveDescent.classOf P = TwelveStack.descentEquiv (TwelveStack.stackClass X) := by
  constructor
  · intro h
    have := congrArg TwelveStack.descentEquiv h
    simpa [stackClassOf] using this
  · intro h
    have := congrArg TwelveStack.descentEquiv.symm h
    simpa [stackClassOf] using this

/-- A real affine Cech chart of a stack pair.

The ring and algebra fields are instance fields, so the cover and the local
point in the last fields are the actual objects over `Spec R`. -/
structure CechAtlas where
  X : TwelveStack.StackPair
  A : Type
  [commRingA : CommRing A]
  [algebraA : Algebra R A]
  etale : Etale (KummerCover.projection R A)
  surjective : Surjective (KummerCover.projection R A)
  point : X.2.action.obj A

namespace CechAtlas

attribute [local instance] CechAtlas.commRingA CechAtlas.algebraA

/-- The scheme presentation obtained from the actual cover and local point. -/
def presentation (C : CechAtlas) : TwelveDescent.Presentation :=
  TwelveStack.presentation C.X C.etale C.surjective C.point

/-- The geometric presentation has exactly the class of its stack pair. -/
theorem class_bridge (C : CechAtlas) :
    stackClassOf C.presentation = TwelveStack.stackClass C.X := by
  have h := TwelveStack.descentEquiv_eq C.X C.etale C.surjective C.point
  have h' := congrArg TwelveStack.descentEquiv.symm h.symm
  simpa [stackClassOf, presentation] using h'

/-- Reading the geometric transition on the identity affine test gives the
actual transporter of the chosen local point. -/
theorem read_identity (C : CechAtlas) :
    C.presentation.datum.read
        (TwelveDescent.asTest (AlgHom.id R C.A)) =
      C.X.2.action.transition C.point := by
  change (TwelveDescent.affineDatum (C.X.2.action.transition C.point)).read
      (TwelveDescent.asTest (AlgHom.id R C.A)) = _
  rw [TwelveDescent.read_affine, TorsorRefinement.pull_id]

/-- Effective Kummer descent on the actual affine Cech chart.  The last line
is the scheme-level descent compatibility on every affine overlap. -/
theorem kummer_model (C : CechAtlas) :
    ∃ a : Rˣ, ∃ u : Frame C.A (a : R),
      FiniteEtaleCover R (KummerAlg (a : R)) ∧
      Equivariant u.chart ∧
      C.presentation.datum.read
          (TwelveDescent.asTest (AlgHom.id R C.A)) = u.cocycle ∧
      C.presentation.datum.arrow = (TwelveDescent.affineDatum u.cocycle).arrow ∧
      ∀ (T : Type) [CommRing T] [Algebra R T]
        (i j : C.A →ₐ[R] T),
        ((C.presentation.datum.read
            (TwelveDescent.asTest (AlgHom.id R C.A))).arrow.pull
              (pairMap i j)).trivialization.hom ≫
            (u.pull j).trivialization.hom =
          (u.pull i).trivialization.hom := by
  let : Module.FaithfullyFlat R C.A :=
    TwelveDescent.faithfullyFlat C.A C.etale C.surjective
  obtain ⟨a, u, hfin, heq, hc, hscheme⟩ :=
    TorsorDescent.dyadic_descent (C.X.2.action.transition C.point)
  refine ⟨a, u, hfin, heq, ?_, ?_, ?_⟩
  · exact (read_identity C).trans hc
  · change (TwelveDescent.affineDatum (C.X.2.action.transition C.point)).arrow = _
    rw [hc]
  · intro T _ _ i j
    rw [read_identity C]
    exact hscheme T i j

end CechAtlas

/-- Every presentation has an affine refinement on which its transition is an
actual finite étale Kummer chart, including the geometric arrow on the fibre
product. -/
theorem presentation_cech_effective (P : TwelveDescent.Presentation) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (x : TwelveDescent.Test P.f A),
      Etale (KummerCover.projection R A) ∧
      Surjective (KummerCover.projection R A) ∧
      ∃ a : Rˣ, ∃ u : Frame A (a : R),
        FiniteEtaleCover R (KummerAlg (a : R)) ∧
        Equivariant u.chart ∧
        P.datum.read x = u.cocycle ∧
        x.val ≫ P.chart = KummerCover.projection R A ≫
          TwelveDescent.spec P.point ∧
        TwelveDescent.twice x.val x.property ≫ P.datum.arrow =
          TwelveDescent.affineArrow u.cocycle ∧
        ∀ (T : Type) [CommRing T] [Algebra R T]
          (i j : A →ₐ[R] T),
          ((P.datum.read x).arrow.pull (pairMap i j)).trivialization.hom ≫
              (u.pull j).trivialization.hom =
            (u.pull i).trivialization.hom := by
  obtain ⟨A, _, _, x, he, hs⟩ := TwelveDescent.affine_refinement P.f
  let : Module.FaithfullyFlat R A :=
    TwelveDescent.faithfullyFlat A he hs
  obtain ⟨a, u, hfin, heq, hc, hscheme⟩ :=
    TorsorDescent.dyadic_descent (P.datum.read x)
  refine ⟨A, inferInstance, inferInstance, x, he, hs, a, u, hfin, heq, hc, ?_, ?_, ?_⟩
  · rw [← P.point_spec, ← Category.assoc, x.property]
  · rw [TwelveDescent.Datum.arrow_refine, hc]
  · intro T _ _ i j
    exact hscheme T i j

/-- An actual stack representative exists for every Cech presentation. -/
theorem presentation_has_stack_representative (P : TwelveDescent.Presentation) :
    ∃ X : TwelveStack.StackPair,
      TwelveStack.stackClass X = stackClassOf P := by
  exact Quotient.exists_rep (stackClassOf P)

/-- The representative can be chosen with the unique effective row among the
actual twelve Kummer stack entries. -/
theorem presentation_has_stack_representative_and_row
    (P : TwelveDescent.Presentation) :
    ∃ X : TwelveStack.StackPair,
      TwelveStack.stackClass X = stackClassOf P ∧
      ∃! p : AffineEntry,
        TwelveStack.Isomorphic (TwelveStack.entry p) X := by
  obtain ⟨X, hX⟩ := presentation_has_stack_representative P
  exact ⟨X, hX, TwelveStack.exactly_once X⟩

/-- The Cech class of a presentation has one and only one listed stack row. -/
theorem presentation_has_unique_stack_row (P : TwelveDescent.Presentation) :
    ∃! p : AffineEntry,
      stackClassOf P = TwelveStack.listedStack p := by
  obtain ⟨p, hp, hu⟩ :=
    ((Function.bijective_iff_existsUnique _).mp TwelveStack.listedStack_bijective)
      (stackClassOf P)
  refine ⟨p, hp.symm, ?_⟩
  intro q hq
  exact hu q hq.symm

/-- An arbitrary jointly covering etale family admits a common affine Cech
chart of the same actual stack class. -/
theorem family_stack_bridge (X : TwelveStack.StackPair)
    (V : Family TwelveDescent.Base) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S)
      (_ : TwelveDescent.Test (total V) S)
      (he : Etale (KummerCover.projection R S))
      (hs : Surjective (KummerCover.projection R S))
      (x : X.2.action.obj S),
      stackClassOf (TwelveStack.presentation X he hs x) =
        TwelveStack.stackClass X := by
  obtain ⟨S, _, _, v, he, hs, x, h⟩ := TwelveStack.on_family X V
  refine ⟨S, inferInstance, inferInstance, v, he, hs, x, ?_⟩
  have h' := congrArg TwelveStack.descentEquiv.symm h.symm
  simpa [stackClassOf] using h'

/-- A local section for the affine-test torsor supplies all the data of a
Čech chart, with its base and point chosen together. -/
theorem exists_cech_atlas (X : TwelveStack.StackPair) : ∃ C : CechAtlas, C.X = X := by
  obtain ⟨U, ⟨s⟩⟩ := X.2.locally
  obtain ⟨A, _, _, _, he, hs, ⟨x⟩⟩ := TwelveStack.affine_section X.2.disjoint s
  exact ⟨{ X := X, A := A, etale := he, surjective := hs, point := x }, rfl⟩

/-- Any atlas coming from local sections can be used. A choice is made only
for this representative, never for the quotient equivalence. -/
def cechOf (X : TwelveStack.StackPair) : CechAtlas := (exists_cech_atlas X).choose

theorem cechOf_X (X : TwelveStack.StackPair) : (cechOf X).X = X :=
  (exists_cech_atlas X).choose_spec

/-- The stack quotient and the Čech-presentation quotient are in bijection.
The comparison sends every pair to the class of its local section atlas. -/
theorem stack_cech_equivalence :
    Function.Bijective TwelveStack.descentEquiv ∧
      ∀ X : TwelveStack.StackPair,
        TwelveStack.descentEquiv (TwelveStack.stackClass X) =
          TwelveDescent.classOf (cechOf X).presentation := by
  refine ⟨TwelveStack.descentEquiv.bijective, fun X => ?_⟩
  have h := (cechOf X).class_bridge
  rw [cechOf_X] at h
  exact ((stackClassOf_eq_stackClass_iff _ _).mp h).symm

/-- Independence of the affine cover, and of the trivializing section,
with the original scheme equivalence relation on the right. -/
theorem cech_same_iff (C D : CechAtlas) :
    TwelveDescent.Same C.presentation D.presentation ↔ TwelveStack.Isomorphic C.X D.X := by
  rw [← stackClassOf_eq_iff, C.class_bridge, D.class_bridge, TwelveStack.stackClass_iff]

/-- The comparison takes the chosen representatives to the same entries as
an arbitrary affine étale chart of each stack class. -/
theorem cechOf_listed (p : AffineEntry) :
    TwelveDescent.classOf (cechOf (TwelveStack.entry p)).presentation =
      TwelveDescent.listed p := by
  rw [← stack_cech_equivalence.2]
  exact TwelveStack.descentEquiv_listed p

end Q478.Twelve.TwelveAtlasStack
