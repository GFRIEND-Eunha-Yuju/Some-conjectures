import FieldJointResult
import FieldJointGen
import FieldJointCode

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta Q478.External
namespace ZeroJoin
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k n : ℕ}

variable [GroupoidLaws D] {K : IntermediateField ℚ ℂ} [NumberField K]

theorem Chart.joint_exists (T : Chart D U A B d w k)
    (f : Spec (CommRingCat.of K) ⟶ S)
    (z : Spec (CommRingCat.of qbar) ⟶ D.U)
    (hb : z ≫ D.p = jointBase K ≫ f)
    (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = z}) :
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E) (hKE : K ≤ E)
      (α : E) (c : Coeff) (values : List Coeff), c.Represents α ∧
      (∀ j, ∃ v ∈ values, (coord T.u z (T.l j) : ℂ) = ((v.eval α : E) : ℂ)) ∧
    let M := commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E)
    ∃ (hEM : E ≤ M) (x : Spec (CommRingCat.of M) ⟶ D.U),
      jointBase M ≫ x = z ∧ x ≫ D.p = jointMap (hKE.trans hEM) ≫ f ∧
      (∃ e : Fin n ≃ {u : Spec (CommRingCat.of M) ⟶ D.R // u ≫ D.t = x},
        ∀ j, jointBase M ≫ (e j).val = (r j).val) ∧
      ∀ {V : Scheme.{0}} {a : V ⟶ S} [Etale a] [Surjective a] (δ : Datum D a)
        (F : δ.Frame (jointBase K ≫ f)), F.anchor = z →
        ∃! G : δ.Frame (jointMap (hKE.trans hEM) ≫ f), G.restrict (jointBase M)
          (by rw [← Category.assoc, joint_comp]) = F := by
  let x : Fin k ⊕ (Fin n × Fin d) → qbar :=
    Sum.elim (fun j => coord T.u z (T.l j))
      (fun p => coord T.r (r p.1).val (T.P.val p.2))
  obtain ⟨E, hE, hKE, hx⟩ := joint_gen K x
  letI : NumberField E := hE
  obtain ⟨α, c, values, hc, hv⟩ := joint_code E
    (fun j : Fin k => (⟨(x (.inl j) : ℂ), hx (.inl j)⟩ : E))
  have he (j : Fin k) : ∃ v ∈ values, (coord T.u z (T.l j) : ℂ) = ((v.eval α : E) : ℂ) := by
    obtain ⟨v, hm, hv'⟩ := hv j
    exact ⟨v, hm, congrArg (fun t : E => (t : ℂ)) hv'⟩
  exact ⟨E, hE, hKE, α, c, values, hc, he, T.joint_split hKE f z hb r
    (fun j => hx (.inl j)) (fun j a => hx (.inr (j, a))) α c hc values he⟩

#print axioms Chart.joint_exists
end ZeroJoin

