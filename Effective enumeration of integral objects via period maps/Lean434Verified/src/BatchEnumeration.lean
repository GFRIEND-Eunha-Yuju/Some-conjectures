import OutputQuotient
import PositiveWordEnumerate

/-!
# Effective output, from the finite-cover certificate to generic classes

`can_enumerate_generic` uses the numerical presentation as input. The `ALL`
argument is a proof obligation, not an oracle or a stream of certificates.
The theorem covers an algebraic finite modification criterion, the word
criterion, and the case where the generic atlas already has finitely many points.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive.Output
noncomputable section
set_option maxHeartbeats 12500000
set_option synthInstance.maxSize 4200
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

section
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- Finiteness of the full geometric atlas, with no bound or list supplied. -/
def FiniteAtlas (U : Type) [CommRing U] : Prop :=
  Set.Finite {z : Sp qbar ⟶ Sp (qbar ⊗[ℤ] U) | z ≫ scalarProjection U = 𝟙 _}

omit [NumberField K] [GroupoidLaws D] in
theorem of_finite (hf : FiniteAtlas U) : CoversAlgebraic T := by
  intro Z ι _ _ hZ _
  exfalso
  apply hZ
  refine Set.Finite.of_injOn (f := fun z => z ≫ ι) ?_ ?_ hf
  · intro z hz
    change (z ≫ ι) ≫ scalarProjection U = 𝟙 _
    rw [Category.assoc]
    exact hz
  · intro x _ y _ h
    exact (cancel_mono ι).mp h

theorem criteria [Algebra (𝓞 K) U] {r : ℕ} (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r))
    (h : CoversAlgebraic T ∨ WordStep D ∨ FiniteAtlas U) : CoversAlgebraic T := by
  rcases h with h | h | h
  · exact h
  · exact algebraic_of_complex T Q (complex_of_period T (period_of_normal (normal_of_word h)))
  · exact of_finite T h
end

theorem can_enumerate_generic :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : CoversAlgebraic T ∨ WordStep D ∨ FiniteAtlas U),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            GenericExact b L)
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_algebraic_enumeration
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_obtain a z m g L h (hc) := run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he
    (criteria T Q progress)
  all_goals try eff
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_apply hc
  exact ⟨h.1, h.2, (exact_of_complete g hb h.1 h.2).generic hb⟩

#print axioms of_finite
#print axioms can_enumerate_generic
end
end Positive.Output
