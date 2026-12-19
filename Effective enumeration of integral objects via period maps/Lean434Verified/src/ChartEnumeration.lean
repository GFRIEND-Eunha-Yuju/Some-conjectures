import StackEnumeration
import ChartStep
import AtlasYoneda

/-! # Uniform enumeration with an atlas presenting a stack by a universal arrow

Correctness is stated on objects of the stack itself. A universal isomorphism
on the given arrow scheme and pointwise étale liftability suffice to use the
table. The uniform effective procedure takes no analytic inputs. -/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open Descent
noncomputable section
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open AtlasComparison
universe u v

section
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

open AtlasYoneda
/-- Simultaneous classification, injectivity and counts for any actual
stack presented by universal arrows and local lifting of its objects. -/
def YonedaTable (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  ∀ (F : Target.{v,u} (placeOpen K s).toScheme)
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
    [∀ X : Over (placeOpen K s).toScheme, IsGroupoid (Value F X)]
    (P : Representation F (diagram D)) (h : P.Cocycle) (hc : P.Pointwise),
    let M := P.ofPointwise h hc
    (∀ Y : Value F (Over.mk b), (restrictStack F b).essImage Y ↔
      ∃! r : Row L, Occurs b L ((overFibre M b).obj Y) r) ∧
    (∀ Y Z : Value F (Over.mk b), ∀ r t : Row L,
      Occurs b L ((overFibre M b).obj Y) r → Occurs b L ((overFibre M b).obj Z) t →
        (r = t ↔ Nonempty (Y ≅ Z))) ∧
    (∃ e : Skeleton (restrictStack F b).EssImageSubcategory ≃ Row L,
      ∀ Y r, e (toSkeleton Y) = r ↔ Occurs b L ((overFibre M b).obj Y.obj) r) ∧
    Finite (Skeleton (Value F (root (placeOpen K s).toScheme))) ∧
    Finite (Skeleton (restrictStack F b).EssImageSubcategory) ∧
    Nat.card (Skeleton (Value F (root (placeOpen K s).toScheme))) = ∑ i, (L i).t ∧
    Nat.card (Skeleton (restrictStack F b).EssImageSubcategory) = ∑ i, (L i).t

theorem CategoricalRows.yoneda_table (h : CategoricalRows b L) : YonedaTable.{u,v} b L := by
  intro F stk grp P coc cov
  exact h.stack_table F (P.ofPointwise coc cov)
end

/-- Conditional form of Theorem 5.1. The unreduced geometric tasks are
spelled out in `ChartData.of_orbit`. The first alternative handles the
separate curve construction. -/
theorem can_enumerate_charts :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : Modification.CoversCurves T ∨ Active.ChartStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            YonedaTable.{u,v} b L ∧ CategoricalRows b L ∧ AllCoverRows b L ∧ AllFamilyRows b L ∧
            Finite (Skeleton (Descent D)) ∧
            Finite (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) ∧
            Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
            Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) = ∑ i, (L i).t)
          ((ALL V : CoverFamilies.Family (placeOpen K s).toScheme,
              getE (Nat.card (Skeleton (CoverData D (CoverFamilies.total V))))) ∧ₑ
            getE (Nat.card (Skeleton (Descent D))) ∧ₑ
            getE (Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory)) ∧ₑ
            getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_generic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  eff_obtain a z m g L h (out) := run K s d w k D U A B T b hi hb (nonempty_places b)
    v p q hv hp hq r Q he (Or.inl (normal_tori_input T Q (progress.imp_right fun k => k.atlas.normal_tori)))
  all_goals try eff
  have hcat := h.2.2.categorical hb
  have hfam := CoverFamilies.familyRows_of_complete g hb h.1 h.2.1
  have counts := hcat.counts
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · rw [counts.2.2.1, counts.2.2.2]
    eff_have num : getE (∑ i, (L i).t)
    · eff_apply can_count_rows K s d w k D U A B T m L <;> eff
    eff_split
    · eff_intro V
      rw [(hfam.exists.choose_spec.count V).2]
      eff
    · eff
  exact ⟨h.1, h.2.1, hcat.yoneda_table, hcat, hcat.coverRows, hfam, counts⟩

#print axioms CategoricalRows.yoneda_table
#print axioms can_enumerate_charts
end
end Positive.Output
