import AtlasYoneda
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure

open AlgebraicGeometry CategoryTheory Limits Opposite
open Positive.Output.AtlasComparison
open Positive.Output.AtlasYoneda

namespace Positive.Output.AtlasDiagonal
noncomputable section

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S : Scheme.{0}}

/-- The actual relation map of a chart-and-arrows diagram. -/
abbrev relation (G : Diagram S) : G.R ⟶ pullback G.p G.p :=
  pullback.lift G.s G.t G.base_eq

attribute [instance] Diagram.finite

/-- The finite field of `Diagram` is available to the geometric API as an instance. -/
theorem relation_finite (G : Diagram S) : IsFinite (relation G) := by
  infer_instance

/-- On affine opens, finite type and formal unramifiedness give quasi-finiteness. -/
theorem locallyQuasiFinite_of_formallyUnramified {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [FormallyUnramified f] : LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    have ht := f.finiteType_appLE hU hV e
    have hu := f.formallyUnramified_appLE hU hV e
    algebraize [(f.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)

/-- Properness supplies the finite type hypothesis for the unramified criterion. -/
theorem finite_of_proper_and_formallyUnramified {X Y : Scheme} (f : X ⟶ Y)
    [IsProper f] [FormallyUnramified f] : IsFinite f := by
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_formallyUnramified f
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- A scheme diagonal is a monomorphism, hence already formally unramified. -/
theorem finite_diagonal_of_proper {X Y : Scheme} (f : X ⟶ Y)
    [IsProper (pullback.diagonal f)] : IsFinite (pullback.diagonal f) :=
  finite_of_proper_and_formallyUnramified (pullback.diagonal f)

/-- Raw chart-and-arrows data before the finiteness of the relation is established. -/
structure RawDiagram (S : Scheme.{0}) where
  U : Scheme.{0}
  R : Scheme.{0}
  p : U ⟶ S
  s : R ⟶ U
  t : R ⟶ U
  base_eq : s ≫ p = t ≫ p
  sourceEtale : Etale s
  targetEtale : Etale t

namespace RawDiagram

abbrev relation (H : RawDiagram S) : H.R ⟶ pullback H.p H.p :=
  pullback.lift H.s H.t H.base_eq

/--
A proper, locally quasi-finite relation supplies the finite arrow field required by
`AtlasYoneda.Diagram`.  The proof is the scheme-level form of the separated-DM
finite-diagonal step.
-/
def toDiagram (H : RawDiagram S) [IsProper H.relation] [LocallyQuasiFinite H.relation] :
    Diagram S where
  U := H.U
  R := H.R
  p := H.p
  s := H.s
  t := H.t
  base_eq := H.base_eq
  finite := IsFinite.of_isProper_of_locallyQuasiFinite H.relation
  sourceEtale := H.sourceEtale
  targetEtale := H.targetEtale

@[simp] theorem toDiagram_relation
    (H : RawDiagram S) [IsProper H.relation] [LocallyQuasiFinite H.relation] :
    AtlasDiagonal.relation H.toDiagram = H.relation := rfl

private theorem etale_relation_fst (H : RawDiagram S) :
    Etale (H.relation ≫ pullback.fst H.p H.p) := by
  rw [relation, pullback.lift_fst]
  exact H.sourceEtale

/-- The first projection recovers the étale source, so the relation itself is
formally unramified, even before assuming properness or finiteness. -/
theorem relation_formallyUnramified (H : RawDiagram S) : FormallyUnramified H.relation := by
  have := H.etale_relation_fst
  exact FormallyUnramified.of_comp H.relation (pullback.fst H.p H.p)

/-- Local quasi-finiteness follows from the source leg alone. -/
theorem relation_locallyQuasiFinite (H : RawDiagram S) : LocallyQuasiFinite H.relation := by
  have := H.etale_relation_fst
  have := locallyOfFiniteType_of_comp H.relation (pullback.fst H.p H.p)
  have := H.relation_formallyUnramified
  exact locallyQuasiFinite_of_formallyUnramified H.relation

/-- The chart pullback of the diagonal is finite as soon as it is proper. -/
theorem finite_relation_of_proper (H : RawDiagram S) [IsProper H.relation] :
    IsFinite H.relation := by
  have := H.relation_formallyUnramified
  exact finite_of_proper_and_formallyUnramified H.relation

/-- Supply the finite relation from properness and the existing étale chart legs. -/
def toDiagramOfProperRelation (H : RawDiagram S) [IsProper H.relation] : Diagram S := by
  have := H.relation_locallyQuasiFinite
  exact H.toDiagram

@[simp] theorem toDiagramOfProperRelation_relation (H : RawDiagram S) [IsProper H.relation] :
    AtlasDiagonal.relation H.toDiagramOfProperRelation = H.relation := rfl

/-- A closed relation is a finite relation in the scheme-theoretic separated case. -/
def toDiagramOfClosedRelation (H : RawDiagram S)
    [IsClosedImmersion H.relation] : Diagram S := H.toDiagram

@[simp] theorem toDiagramOfClosedRelation_relation (H : RawDiagram S)
    [IsClosedImmersion H.relation] :
    AtlasDiagonal.relation H.toDiagramOfClosedRelation = H.relation := rfl

end RawDiagram

/-- Properness and local quasi-finiteness, with no flatness assumption, imply a finite relation. -/
theorem finite_relation_of_proper_and_locallyQuasiFinite
    (G : Diagram S) [IsProper (relation G)] [LocallyQuasiFinite (relation G)] :
    IsFinite (relation G) := by
  exact IsFinite.of_isProper_of_locallyQuasiFinite (relation G)

/--
The unramified part of the DM condition is recorded separately.  It gives an open
immersion of the relation's diagonal once the relation is locally of finite type.
This theorem does not assert `Etale`.
-/
theorem relation_diagonal_openImmersion_of_formallyUnramified
    (G : Diagram S) [FormallyUnramified (relation G)]
    [LocallyOfFiniteType (relation G)] :
    IsOpenImmersion (pullback.diagonal (relation G)) := by
  infer_instance

/-- The same unramified conclusion for raw data. -/
theorem RawDiagram.relation_diagonal_openImmersion_of_formallyUnramified
    (H : RawDiagram S) [FormallyUnramified H.relation]
    [LocallyOfFiniteType H.relation] :
    IsOpenImmersion (pullback.diagonal H.relation) := by
  infer_instance

/--
Flatness and finite presentation are the extra hypotheses needed to upgrade the
unramified relation to an étale one.
-/
theorem relation_etale_of_flat_and_finitePresentation
    (G : Diagram S) [Flat (relation G)] [FormallyUnramified (relation G)]
    [LocallyOfFinitePresentation (relation G)] : Etale (relation G) := by
  exact Etale.of_formallyUnramified_of_flat (relation G)

/-- The corresponding upgrade for raw data. -/
theorem RawDiagram.relation_etale_of_flat_and_finitePresentation
    (H : RawDiagram S) [Flat H.relation] [FormallyUnramified H.relation]
    [LocallyOfFinitePresentation H.relation] : Etale H.relation := by
  exact Etale.of_formallyUnramified_of_flat H.relation

namespace Representation

variable {F : Target S} {G : Diagram S}

/-- The universal classifier transports finite arrow fibres to finite isomorphism layers. -/
theorem finite_iso_of_finite_fibre (P : Representation F G)
    {W : Over S} (x y : W ⟶ G.chart) (h : Finite (G.Fibre x y)) :
    Finite ((res F x).obj P.A ≅ (res F y).obj P.A) := by
  have : Finite (G.Fibre x y) := h
  exact Finite.of_injective (P.classify x y) (P.classify x y).injective

/-- In particular, a finite self-arrow fibre gives a finite local automorphism layer. -/
theorem finite_local_automorphisms_of_finite_fibre (P : Representation F G)
    {W : Over S} (x : W ⟶ G.chart) (h : Finite (G.Fibre x x)) :
    Finite ((res F x).obj P.A ≅ (res F x).obj P.A) := by
  exact finite_iso_of_finite_fibre P x x h

/-- The atlas reconstructed by `AtlasYoneda` has the same actual relation map. -/
theorem atlas_relation_eq (P : Representation F G) :
    relation (diagram P.atlas) = relation G := rfl

/-- The finiteness supplied to the reconstructed atlas is the original relation finiteness. -/
theorem atlas_relation_finite (P : Representation F G) : IsFinite (relation (diagram P.atlas)) := by
  exact relation_finite (diagram P.atlas)

end Representation

#print axioms locallyQuasiFinite_of_formallyUnramified
#print axioms finite_of_proper_and_formallyUnramified
#print axioms finite_diagonal_of_proper
#print axioms RawDiagram.relation_locallyQuasiFinite
#print axioms RawDiagram.finite_relation_of_proper
#print axioms RawDiagram.toDiagramOfProperRelation
#print axioms Representation.atlas_relation_finite

end
end Positive.Output.AtlasDiagonal
