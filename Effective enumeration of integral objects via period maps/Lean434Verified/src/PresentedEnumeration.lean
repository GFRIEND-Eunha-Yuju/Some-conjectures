import PlaceInput
import StackUnits

/-! # Effective rows for an integral presentation with a specified target stack

The ideal generator lists and the equations are computational inputs. The
geometric tests for the arrows and the stack do not enter the computation.
They identify its answer with the essential image on the actual stack and give
effective counts for the integral and generic categories. Termination here
still requires the indicated geometric condition.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput
noncomputable section
set_option maxHeartbeats 16500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v

/-- The output is tied to the given family on the atlas and its descent
isomorphism. It includes the actual number of stack isomorphism classes. -/
theorem can_enumerate_presented :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), ALL (S : Finset (FinPlace K)) (h : Presents S rows),
      INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (hu : GeometricUnit (D := D) t.arrow)
        (hi : GeometricInverse (D := D) t.arrow),
      letI : GroupoidLaws D := t.laws_of_geometric hu hi
      ALL (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K (products rows)).ι),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : Modification.CoversCurves T ∨ Active.ChartStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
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
        (getE (Nat.card (Skeleton (Value F (root (placeOpen K (products rows)).toScheme)))) ∧ₑ
          getE (Nat.card (Skeleton (restrictStack F h.generic).EssImageSubcategory)) ∧ₑ
          getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
          getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_charts.{u,v}
  eff_intro K _ hK rows S h d w k D F stk grp t hu hi
  let : GroupoidLaws D := t.laws_of_geometric hu hi
  eff_intro U A B _ _ _ _ _ T hT v p q hv hp hq r Q he hQ progress
  eff_have gs : getE (products rows)
  · eff_apply can_products K rows <;> eff
  eff_obtain a z m g L result (out) := run K (products rows) d w k D U A B T h.generic hT
    h.generic_over v p q hv hp hq r Q he progress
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
    eff_have num : getE (∑ i, (L i).t)
    · eff_apply can_count_rows K (products rows) d w k D U A B T m L <;> eff
    eff
  exact ⟨hc,hb,cat,cov,fam,tab⟩

#print axioms can_enumerate_presented
end
end Positive.Output
