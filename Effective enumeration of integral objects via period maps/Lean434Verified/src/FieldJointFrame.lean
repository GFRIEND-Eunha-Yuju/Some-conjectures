import FieldJointTable

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta Q478.External

namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

theorem joint_arrows {S : Scheme.{0}} (D : Atlas S)
    {E M : IntermediateField ℚ ℂ} [NumberField E] [NumberField M] (hEM : E ≤ M)
    (x : Spec (CommRingCat.of E) ⟶ D.U) (z : Spec (CommRingCat.of qbar) ⟶ D.U)
    (hz : z = jointBase E ≫ x) {n : ℕ}
    (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = z})
    (hr : ∀ j, ∃ v : Spec (CommRingCat.of E) ⟶ D.R, jointBase E ≫ v = (r j).val) :
    ∃ e : Fin n ≃ {u : Spec (CommRingCat.of M) ⟶ D.R // u ≫ D.t = jointMap hEM ≫ x},
      ∀ j, jointBase M ≫ (e j).val = (r j).val := by
  have h : z = jointBase M ≫ jointMap hEM ≫ x := by
    rw [← Category.assoc, joint_comp, hz]
  clear hz
  subst z
  apply joint_table
  intro j
  obtain ⟨v, hv⟩ := hr j
  exact ⟨jointMap hEM ≫ v, by rw [← Category.assoc, joint_comp, hv]⟩

theorem joint_frame {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : A ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] (hKE : K ≤ E)
    (f : Spec (CommRingCat.of K) ⟶ S)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff)
    {R : Type} [CommRing R] (φ : R →+* E)
    {T : Set R} (hT : Algebra.adjoin ℤ T = ⊤)
    (hv : ∀ s ∈ T, ∃ v ∈ values, φ s = v.eval α)
    (i : Spec (CommRingCat.of R) ⟶ D.U)
    (z : Spec (CommRingCat.of qbar) ⟶ D.U)
    (hz : z = jointBase E ≫ Spec.map (CommRingCat.ofHom φ) ≫ i)
    {n : ℕ} (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = z})
    (hn : 0 < n) (F : d.Frame (jointBase K ≫ f)) (hs : F.anchor = z) :
    let M := commonField (badPrimeJointBound ([(c,values)],0)) (n * Module.finrank ℚ E)
    let hKM : K ≤ M := hKE.trans (joint_contains E α c hc values n hn)
    ∃! G : d.Frame (jointMap hKM ≫ f), G.restrict (jointBase M)
      (by rw [← Category.assoc, joint_comp]) = F := by
  let B := badPrimeJointBound ([(c,values)],0)
  let M := commonField B (n * Module.finrank ℚ E)
  let hKM : K ≤ M := hKE.trans (joint_contains E α c hc values n hn)
  rw [← hs] at r hz
  obtain ⟨y, hy, hu⟩ := Datum.Frame.arrow_table_descent E α c hc values φ hT hv i F hz
    B n le_rfl r n le_rfl
  have ey : y = jointMap hKM ≫ f := by
    apply (cancel_epi (jointBase M)).mp
    rw [← Category.assoc, joint_comp]
    exact hy
  subst y
  exact hu

#print axioms joint_arrows
#print axioms joint_frame
end Bridge434.Cech


