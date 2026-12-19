import RelativeStep
import ChartFiniteType
import PlaceClasses
import FlagIsometry

/-!
# The arithmetic search with a real polarized local lifting, at one embedding

Fix one cover of the reduced complex atlas. The estimate below concerns only
one family of germs selected from that cover. All of this is used in the
correctness proof. The effective inputs and output rows are those of the
original integral groupoid.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Twelve.PolarizedFrames Positive.PathGeneration
open scoped TensorProduct
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open FlagIsometry
variable {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}

/-- The linear algebra of one real polarized period domain. The countable
subgroup acts directly on the given real vector space. -/
structure PolarizedCover (J : ComplexAtlas D) where
  W : Type
  [addW : AddCommGroup W]
  [modW : Module ℝ W]
  V : Type
  [normV : NormedAddCommGroup V]
  [modV : NormedSpace ℂ V]
  [finV : FiniteDimensional ℂ V]
  M : Model V
  b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V
  Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  c : ℂ
  form : ∀ u v, M.h (realIn b u) (realIn b v) = c * (Q u v : ℂ)
  Γ : Subgroup (W ≃ₗ[ℝ] W)
  [count : Countable Γ]
  pres : Γ ≤ realIsometries Q
  presentation : letI := subgroupAction b Q c form Γ pres
                 J.reduced.GermPresentation.{0} Γ M

namespace PolarizedCover
attribute [local instance] addW modW normV modV finV count
variable (P : PolarizedCover J)

@[instance_reducible] def flagAction : MulAction P.Γ (Flag P.M) :=
  subgroupAction P.b P.Q P.c P.form P.Γ P.pres

attribute [local instance] flagAction

/-- Select a chart containing each point. This choice is shared by the
estimate and the construction of the period covering. -/
def selected (x : J.reduced.obj.ratPt) : LiftGerm (Flag P.M) x :=
  let A := P.presentation
  let i := (A.cover x).choose
  ⟨A.dom i, A.isOpen i, (A.cover x).choose_spec, A.val i, A.hol i,
   (discrete_fibres_iff_isolated _).mpr (A.isolated i)⟩

theorem orbits : J.reduced.GermOrbits P.Γ P.selected := by
  intro x y r hx hy
  let A := P.presentation
  exact MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp
    (A.orbits (A.cover x).choose (A.cover y).choose r hx hy).symm)

theorem horizontal (x : J.reduced.obj.ratPt) : (P.selected x).BranchHorizontal :=
  ((P.selected x).branchHorizontal_iff).mpr
    (P.presentation.horizontal (P.presentation.cover x).choose)

/-- The remaining section bound for precisely the real representation and
reduced charts in `P`, transported along reduction. -/
def Estimate : Prop :=
  letI := finiteDimensional_real P.b
  FibreEstimates P.Γ P.W J (J.liftReduced P.selected)

end PolarizedCover

variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (σ : Sp ℂ ⟶ S)

/-- There is no need to supply a map of atlases, a complex group action,
an SFT proof or a generic point of a component to the algorithm. -/
theorem normalStep_of_polarized [S.IsSeparated] [GroupoidLaws D]
    (quo : OpenQuotients)
    (lifts : letI := ChartFiniteType.pullback_sft T σ
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D σ), P.Estimate) :
    PlaceFiber.NormalStepAt D σ := by
  have := ChartFiniteType.obj_affine T
  let := ChartFiniteType.pullback_sft T σ
  obtain ⟨P, est⟩ := lifts
  let J := RelativeDiagonal.J₀ D σ
  let := P.addW
  let := P.modW
  let := P.normV
  let := P.modV
  let := P.finV
  let := P.count
  let := P.flagAction
  let := finiteDimensional_real P.b
  exact (ChartStepAt.of_relative (RelativeDiagonal.scalarAtlas D σ)
    (J.liftReduced P.selected) (J.germOrbits_liftReduced P.orbits)
    (holAt_subgroupAction P.b P.Q P.c P.form P.Γ P.pres)
    (J.branchHorizontal_liftReduced P.horizontal) quo est).normal

#print axioms PolarizedCover.orbits
#print axioms PolarizedCover.horizontal
#print axioms normalStep_of_polarized
end Positive.Active
end

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Positive.Output.PlaceClasses
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation Active
universe u v
/-- Conditional §5.1. The analytic witnesses occur only in the correctness
hypotheses of `Can`. The output supplies a computable descent table, counts,
and the exact essential-image criterion, including uniqueness of the row. -/
theorem can_enumerate_polarized (quo : OpenQuotients) :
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
        (_ : letI := ChartFiniteType.pullback_sft T (affineMap K ℂ ≫ h.generic)
             ∃ P : PolarizedCover (RelativeDiagonal.J₀ D (affineMap K ℂ ≫ h.generic)), P.Estimate),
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
  have run := PlaceClasses.can_enumerate_classes.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE lifts
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress := normalStep_of_polarized T (affineMap K ℂ ≫ h.generic) quo lifts
  eff_apply run K rows d w k r v p q E unitCode invCode S h D F t U A B T hv H hq hE progress
  all_goals eff

#print axioms Positive.Output.PlaceClasses.can_enumerate_polarized
end Positive.Output.PlaceClasses
end
