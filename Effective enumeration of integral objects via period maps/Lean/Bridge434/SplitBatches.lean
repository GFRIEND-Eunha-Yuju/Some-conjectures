import SplitBatch
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem can_batch :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k a : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : ∀ j, z j ≫ D.p = jointBase K ≫ b)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → Code, INPUT p : Fin d → Code, INPUT q : Fin k → Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      getE (fun i j => coord T.u (z i) (T.l j)) ⟶ₑ
      SOME (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z))
        (L : Fin m → Batch D),
        ensureE (∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE m ∧ₑ getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  eff_intro K _ hK s d w k a D _ U A B _ _ _ _ _ T z b hi hz hb hs v p q hv hp hq hcoord
  letI := T.qc
  eff_obtain m g := OrbitChart.can_first_codes (placeOpen K s).toScheme D U A B a d w k T z v q hv hq
  all_goals try eff
  eff_obtain L hL (hdata) := can_choose_spec (Fin m) (fun _ => Batch D)
    (fun i => Batch.Correct b (z (g i).val)) (fun _ => Batch.Data T)
  · eff
  · eff_intro i
    eff_obtain M hM hG h x j r n e t f hf (hh) := can_anchor_forms K s d w k D U A B T
      (z (g i).val) b hi (hz _) hb hs v p q hv hp hq
    all_goals try eff
    eff_use (⟨M,h,x,j,r,n,e,t,f⟩ : Batch D)
    eff_split
    · eff_apply hh
    exact hf
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_split
    · eff
    eff_split
    · eff
    eff_apply hdata
  exact hL

#print axioms can_batch
end
end ZeroJoin

