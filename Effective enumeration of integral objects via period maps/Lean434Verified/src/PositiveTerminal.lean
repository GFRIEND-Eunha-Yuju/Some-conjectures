import PositiveNode
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

theorem can_terminal :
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
      INPUT l : List (Fin k → qbar), ALL (f : Eqns k) (_ : Valid T b f)
        (_ : ∀ x, x ∈ l ↔ x ∈ points f),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ ∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq l f hf hl
  obtain ⟨z,hz,he⟩ := lift_list T b hf l hl
  have heq : (fun i j => coord T.u (z i) (T.l j)) = fun i => l.get i := funext he
  eff_have hcoord : getE (fun i j => coord T.u (z i) (T.l j))
  · rw [heq]
    eff
  eff_obtain m g L hL (hc) := can_batch K s d w k l.length D U A B T z b hi hz.1 hb hs v p q hv hp hq
  all_goals try eff

  eff_use l.length
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_split
    · eff
    eff_split
    · eff_apply hcoord
    eff_apply hc
  exact ⟨hz,hL⟩

#print axioms can_terminal
end
end Positive


