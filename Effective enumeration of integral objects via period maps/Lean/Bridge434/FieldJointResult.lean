import FieldJointChart
import FieldJointFrame

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta Q478.External
namespace ZeroJoin
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

variable {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k n : ℕ}

variable [GroupoidLaws D] {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]

theorem Chart.joint_split (T : Chart D U A B d w k) (hKE : K ≤ E)
    (f : Spec (CommRingCat.of K) ⟶ S)
    (z : Spec (CommRingCat.of qbar) ⟶ D.U)
    (hb : z ≫ D.p = jointBase K ≫ f)
    (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = z})
    (hx : ∀ j, (coord T.u z (T.l j) : ℂ) ∈ E)
    (hr : ∀ j a, (coord T.r (r j).val (T.P.val a) : ℂ) ∈ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff)
    (hv : ∀ j, ∃ v ∈ values, (coord T.u z (T.l j) : ℂ) = ((v.eval α : E) : ℂ)) :
    let M := commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E)
    ∃ (hEM : E ≤ M) (x : Spec (CommRingCat.of M) ⟶ D.U),
      jointBase M ≫ x = z ∧ x ≫ D.p = jointMap (hKE.trans hEM) ≫ f ∧
      (∃ e : Fin n ≃ {u : Spec (CommRingCat.of M) ⟶ D.R // u ≫ D.t = x},
        ∀ j, jointBase M ≫ (e j).val = (r j).val) ∧
      ∀ {V : Scheme.{0}} {a : V ⟶ S} [Etale a] [Surjective a] (δ : Datum D a)
        (F : δ.Frame (jointBase K ≫ f)), F.anchor = z →
        ∃! G : δ.Frame (jointMap (hKE.trans hEM) ≫ f), G.restrict (jointBase M)
          (by rw [← Category.assoc, joint_comp]) = F := by
  let M := commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E)
  let j := r.symm ⟨z ≫ D.unit, by simp⟩
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hEM : E ≤ M := joint_contains E α c hc values n hn
  obtain ⟨φ, hφ, hz, hrows⟩ := T.joint_data E z r hx hr
  let y := Spec.map (CommRingCat.ofHom φ) ≫ T.u.inv
  have he : jointBase M ≫ jointMap hEM ≫ y = z := by
    rw [← Category.assoc, joint_comp]
    exact hz.symm
  refine ⟨hEM, jointMap hEM ≫ y, he, ?_, joint_arrows D hEM y z hz r hrows, ?_⟩
  · apply (cancel_epi (jointBase M)).mp
    rw [← Category.assoc, he, hb, ← Category.assoc, joint_comp]
  · intro V a _ _ δ F hs
    refine joint_frame δ hKE f α c hc values φ T.joint_adjoin ?_ T.u.inv z hz r hn F hs
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hm, hv'⟩ := hv i
    exact ⟨v, hm, Subtype.ext ((hφ _).trans hv')⟩

#print axioms Chart.joint_split
end ZeroJoin

