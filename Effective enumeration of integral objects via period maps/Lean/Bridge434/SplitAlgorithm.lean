import SplitTower
import SplitDomain
import SplitClassify
import ZeroInputRows
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem can_anchor_forms :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (z : Spec (CommRingCat.of qbar) ⟶ D.U)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : z ≫ D.p = jointBase K ≫ b)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → Code, INPUT p : Fin d → Code, INPUT q : Fin k → Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      getE (fun j => coord T.u z (T.l j)) ⟶ₑ
      SOME (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : IsGalois ℚ M)
        (h : K ≤ M) (x : Spec (CommRingCat.of M) ⟶ D.U) (m : ℕ)
        (r : Fin (m+1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
        letI : Algebra K M := (IntermediateField.inclusion h).toRingHom.toAlgebra
        SOME (n : ℕ) (e : Fin n ≃ (M ≃ₐ[K] M)) (t : ℕ) (f : Fin t → Twist K D x),
          ensureE (jointBase M ≫ x = z ∧ AllFrames (D := D) h b z ∧
            ∀ c : Twist K D x, (c.Realized s b ↔ ∃ j, c.Gauge (f j)) ∧
              ∀ j y, c.Gauge (f j) → c.Gauge (f y) → j = y)
            (nfData M ∧ₑ getE m ∧ₑ getE (T.rows r) ∧ₑ getE n ∧ₑ
              getE (fun i => ⇑(e i)) ∧ₑ getE t ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T z b hi hz hb hs v p q hv hp hq hcoord
  letI := T.qc
  eff_obtain m r := can_input_rows (placeOpen K s).toScheme D U A B z d w k T v hv
  all_goals try eff
  cases m with
  | zero => exact Fin.elim0 (r.symm ⟨z ≫ D.unit, by simp⟩)
  | succ m =>
    eff_have hpred : getE m
    · rw [show m = (m+1)-1 by omega]
      eff
    eff_obtain M hM hG h x r' ha (hd) := can_split_domain (placeOpen K s).toScheme D U A B K b z hz d k (m+1) w T r
    all_goals try eff
    obtain ⟨hx,hp',he,hF⟩ := ha
    letI : Algebra K M := (IntermediateField.inclusion h).toRingHom.toAlgebra
    letI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
    have hin : ∀ y : K, (algebraMap K M y : ℂ) = (y : ℂ) := fun _ => rfl
    have hxp := split_tower (M := M) (D := D) s b hb x hp'
    eff_obtain n e t f hf (hc) := can_classify_at K M hin s m d k D U A B w T x b r'
      hi hxp hb (split_surj r r' hx he) hs p q hp hq
    all_goals try eff
    eff_use M
    eff_use hM
    eff_use hG
    eff_use h
    eff_use x
    eff_use m
    eff_use r'
    eff_use n
    eff_use e
    eff_use t
    eff_use f
    eff_split
    · eff_split
      · eff
      eff_split
      · eff
      eff_split
      · eff
      eff
    exact ⟨hx,hF,hf⟩

#print axioms can_anchor_forms
end
end ZeroJoin

