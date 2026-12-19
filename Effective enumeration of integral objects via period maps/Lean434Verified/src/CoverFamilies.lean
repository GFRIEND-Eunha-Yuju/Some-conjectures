import CoverRefinement
import Mathlib.AlgebraicGeometry.Cover.Sigma

/-!
# Descent classes on jointly surjective étale families

Use the coproduct of a small family as its presentation. Refinement maps act by geometric
pullback on these presentations. The resulting presheaf of isomorphism classes is naturally
isomorphic to the constant presheaf of output rows. For two unrelated families we can test
row equality on the family of all pairwise fibre products.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open NumberField ZeroJoin OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith Q478.External

noncomputable section
namespace Positive.Output.CoverFamilies
open Descent
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

/-- Small families in the big étale precoverage, with the usual refinement morphisms. -/
abbrev Family (S : Scheme.{0}) := Scheme.Cover.{0} (Scheme.precoverage @Etale) S

section Geometry
variable {S : Scheme.{0}} {U V W : Family S}

/-- No member of the family needs to be surjective on its own. -/
theorem sigma_iff {I : Type} {X : I → Scheme.{0}} (f : ∀ i, X i ⟶ S) :
    Etale (Sigma.desc f) ∧ Surjective (Sigma.desc f) ↔
      (∀ i, Etale (f i)) ∧ (∀ s : S, ∃ i x, f i x = s) := by
  constructor
  · rintro ⟨he, hs⟩
    constructor
    · intro i
      rw [← Sigma.ι_comp_desc f i]
      infer_instance
    · intro s
      obtain ⟨y, hy⟩ := hs.surj s
      obtain ⟨⟨i, x⟩, rfl⟩ := (sigmaMk X).surjective y
      exact ⟨i, x, by simpa only [sigmaMk_mk, ← Scheme.Hom.comp_apply,
        Sigma.ι_comp_desc] using hy⟩
  · rintro ⟨he, hc⟩
    refine ⟨IsZariskiLocalAtSource.sigmaDesc (P := @Etale) he, ⟨fun s ↦ ?_⟩⟩
    obtain ⟨i, x, hx⟩ := hc s
    exact ⟨Sigma.ι X i x, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hx]⟩

/-- The covering map of the disjoint union. -/
def total (U : Family S) : ∐ U.X ⟶ S := Sigma.desc U.f

theorem total_cover (U : Family S) : Etale (total U) ∧ Surjective (total U) :=
  (sigma_iff U.f).mpr ⟨U.map_prop, U.exists_eq⟩

instance (U : Family S) : Etale (total U) := (total_cover U).1
instance (U : Family S) : Surjective (total U) := (total_cover U).2

/-- Collapse a refinement using the coproduct functor on scheme covers. -/
def induced (r : V ⟶ U) : ∐ V.X ⟶ ∐ U.X :=
  (Scheme.Cover.Hom.sigma r).h₀ default

@[reassoc] theorem ι_induced (r : V ⟶ U) (i : V.I₀) :
    Sigma.ι V.X i ≫ induced r = r.h₀ i ≫ Sigma.ι U.X (r.s₀ i) := by
  unfold induced Scheme.Cover.Hom.sigma
  exact Sigma.ι_comp_desc _ _

theorem induced_total (r : V ⟶ U) : induced r ≫ total U = total V :=
  (Scheme.Cover.Hom.sigma r).w₀ default

/-- The two canonical refinements indexed by all pairs of charts. -/
def left (U V : Family S) : U.inter V ⟶ U :=
  PreZeroHypercover.interFst U.toPreZeroHypercover V.toPreZeroHypercover

def right (U V : Family S) : U.inter V ⟶ V :=
  PreZeroHypercover.interSnd U.toPreZeroHypercover V.toPreZeroHypercover

variable (D : Atlas S) [GroupoidLaws D]

/-- This map pulls back the given charts and overlap arrows along `induced r`. -/
def pull (r : V ⟶ U) : CoverData D (total U) ⥤ CoverData D (total V) :=
  refinementFunctor D (induced r) (induced_total r)

/-- Passage to global isomorphism classes by actual gluing. -/
def glueClass (U : Family S) : Skeleton (CoverData D (total U)) ≃ Skeleton (Descent D) :=
  let F := (stackEquivalence D (total U)).symm.functor
  Equiv.ofBijective F.mapSkeleton.obj ⟨F.mapSkeleton_injective, F.mapSkeleton_surjective⟩

theorem glueClass_obj (U : Family S) (P : CoverData D (total U)) :
    glueClass D U (toSkeleton P) = toSkeleton ((gluingFunctor D (total U)).obj P) :=
  (gluingFunctor D (total U)).mapSkeleton_obj_toSkeleton P

/-- A square of classes commutes even though the square of functors commutes up to iso. -/
theorem glue_pull (r : V ⟶ U) (x : Skeleton (CoverData D (total U))) :
    glueClass D V ((pull D r).mapSkeleton.obj x) = glueClass D U x := by
  rw [← toSkeleton_fromSkeleton_obj x, Functor.mapSkeleton_obj_toSkeleton, glueClass_obj,
    glueClass_obj]
  exact congr_toSkeleton_of_iso ((refinementGluingIso D (induced r) (induced_total r)).app _).symm

/-- A genuine contravariant functor on families, with strict identity and composition laws. -/
def classes : (Family S)ᵒᵖ ⥤ Type 1 where
  obj U := Skeleton (CoverData D (total U.unop))
  map r := TypeCat.ofHom (pull D r.unop).mapSkeleton.obj
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (glueClass D U.unop).injective (glue_pull D (𝟙 U.unop) x)
  map_comp {U V W} r s := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply (glueClass D W.unop).injective
    exact (glue_pull D (s.unop ≫ r.unop) x).trans
      ((glue_pull D s.unop ((pull D r.unop).mapSkeleton.obj x)).trans (glue_pull D r.unop x)).symm

/-- In particular the map on classes is independent of the choices in a refinement. -/
theorem parallel (r s : V ⟶ U) : (classes D).map r.op = (classes D).map s.op := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact (glueClass D V).injective ((glue_pull D r x).trans (glue_pull D s x).symm)

end Geometry

section Classification
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {a m : ℕ} {z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U)} {L : Fin m → Batch D}
  (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z))
  (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
  (hz : Complete (D := D) b z) (hL : ∀ i, Batch.Correct b (z (g i).val) (L i))
  {U V W : Family (placeOpen K s).toScheme}

/-- Use the batch certificates once, on the glued object, for every family. -/
def rows (U : Family (placeOpen K s).toScheme) : Skeleton (CoverData D (total U)) ≃ Row L :=
  (glueClass D U).trans (((exact_of_complete g hb hz hL).generic hb).integralRows hb)

theorem rows_spec (P : CoverData D (total U)) (r : Row L) :
    rows g hb hz hL U (toSkeleton P) = r ↔ Represents L b ((gluingFunctor D (total U)).obj P) r := by
  rw [rows, Equiv.trans_apply, glueClass_obj]
  exact GenericExact.integralRows_spec _ hb _ _

theorem naturality (r : V ⟶ U) (x : Skeleton (CoverData D (total U))) :
    rows g hb hz hL V ((pull D r).mapSkeleton.obj x) = rows g hb hz hL U x := by
  rw [rows, rows, Equiv.trans_apply, Equiv.trans_apply, glue_pull]

/-- A single natural isomorphism over all small étale families and all their refinements. -/
def rowIso : classes D ≅ (Functor.const (Family (placeOpen K s).toScheme)ᵒᵖ).obj
    (ULift.{1} (Row L)) := by
  refine NatIso.ofComponents (fun U ↦ ((rows g hb hz hL U.unop).trans Equiv.ulift.symm).toIso) ?_
  intro U V r
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact congrArg ULift.up.{1} (naturality g hb hz hL r.unop x)

/-- Any common refinement detects equality, independently of both refinement maps. -/
theorem same_row_iff (p : W ⟶ U) (q : W ⟶ V) (P : CoverData D (total U))
    (Q : CoverData D (total V)) :
    rows g hb hz hL U (toSkeleton P) = rows g hb hz hL V (toSkeleton Q) ↔
      Nonempty ((pull D p).obj P ≅ (pull D q).obj Q) := by
  rw [← naturality g hb hz hL p, ← naturality g hb hz hL q,
    (rows g hb hz hL W).injective.eq_iff, Functor.mapSkeleton_obj_toSkeleton,
    Functor.mapSkeleton_obj_toSkeleton, toSkeleton_eq_toSkeleton_iff]

/-- No relation between the input families has to be supplied. Compare on `Uᵢ ×[S] Vⱼ`. -/
theorem same_row_inter_iff (P : CoverData D (total U)) (Q : CoverData D (total V)) :
    rows g hb hz hL U (toSkeleton P) = rows g hb hz hL V (toSkeleton Q) ↔
      Nonempty ((pull D (left U V)).obj P ≅ (pull D (right U V)).obj Q) :=
  same_row_iff g hb hz hL (left U V) (right U V) P Q

end Classification

#print axioms sigma_iff
#print axioms total_cover
#print axioms glue_pull
#print axioms classes
#print axioms parallel
#print axioms rows_spec
#print axioms rowIso
#print axioms same_row_inter_iff

end Positive.Output.CoverFamilies
end
