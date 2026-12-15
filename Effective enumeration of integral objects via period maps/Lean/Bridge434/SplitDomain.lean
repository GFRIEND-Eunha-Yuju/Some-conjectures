import SplitCoordinates
import FieldCodeJoint
import FieldJointResult
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]

def AllFrames (h : K ≤ M) (f : Spec (CommRingCat.of K) ⟶ S)
    (z : Spec (CommRingCat.of qbar) ⟶ D.U) : Prop :=
  ∀ {V : Scheme.{0}} {a : V ⟶ S} [Etale a] [Surjective a] (δ : Datum D a)
    (F : δ.Frame (jointBase K ≫ f)), F.anchor = z →
    ∃! G : δ.Frame (jointMap h ≫ f), G.restrict (jointBase M)
      (by rw [← Category.assoc, joint_comp]) = F

theorem can_split_domain :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (K : IntermediateField ℚ ℂ) [NumberField K]
      (f : Spec (CommRingCat.of K) ⟶ S) (z : Spec (CommRingCat.of qbar) ⟶ D.U)
      (_ : z ≫ D.p = jointBase K ≫ f), nfData K ⟶ₑ
      INPUT d k n : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k)
        (r : Fin n ≃ {a : Spec (CommRingCat.of qbar) ⟶ D.R // a ≫ D.t = z}),
      getE (fun j => coord T.u z (T.l j)) ⟶ₑ getE (T.rows r) ⟶ₑ
      SOME (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : IsGalois ℚ M)
        (h : K ≤ M) (x : Spec (CommRingCat.of M) ⟶ D.U)
        (e : Fin n ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
        ensureE (jointBase M ≫ x = z ∧ x ≫ D.p = jointMap h ≫ f ∧
          (∀ j, jointBase M ≫ (e j).val = (r j).val) ∧ AllFrames (D := D) h f z)
          (nfData M ∧ₑ getE (fun j => coord T.u x (T.l j)) ∧ₑ getE (T.rows e))) := by
  eff_intro S D _ U A B _ _ _ _ K _ f z hb hK d k n w T r hz hr
  let l := jointList (fun j => coord T.u z (T.l j)) (T.rows r)
  have hn : 0 < n := Nat.zero_lt_of_lt (r.symm ⟨z ≫ D.unit,by simp⟩).isLt
  eff_obtain α c values hv (hm) := can_field_joint K l n hn
  · eff
  · unfold l
    eff
  · eff
  let M := fieldCodeCommon (fieldCodeBase K l) n c values
  obtain ⟨h,x,hx,hp,⟨e,he⟩,hF⟩ := T.joint_split (fieldCodeBase_incl K l) f z hb r
    (fun j => fieldCodeBase_mem K l _ (jointList_left _ _ j))
    (fun j i => fieldCodeBase_mem K l _ (jointList_right _ _ j i))
    α c hv.1 values (fun j => hv.2.1 _ (jointList_left _ _ j))
  eff_use M
  eff_use (inferInstance : NumberField M)
  eff_use (inferInstance : IsGalois ℚ M)
  eff_use (fieldCodeBase_incl K l).trans h
  eff_use x
  eff_use e
  eff_split
  · eff_split
    · unfold M; eff
    eff_split
    · eff_intro j
      eff_change exactC (coord T.u x (T.l j) : ℂ)
      rw [coord_joint T.u x z hx]
      eff
    · eff_intro j i
      eff_change exactC (coord T.r (e j).val (T.P.val i) : ℂ)
      rw [coord_joint T.r _ _ (he j)]
      eff_change getE (T.rows r j i)
      eff
  exact ⟨hx,hp,he,hF⟩

#print axioms can_split_domain
end
end ZeroJoin

