import IntPadic
import FramePadic
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem intPadic_anchor (l : List (Coeff × List Coeff)) (b : ℕ)
    (B : ℕ) (hB : badPrimeJointBound (l,b) ≤ B)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E] (incl : K ≤ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff) (ha : (c,values) ∈ l)
    {R : Type} [CommRing R] (φ : R →+* E)
    {T : Set R} (hT : Algebra.adjoin ℤ T = ⊤)
    (hv : ∀ s ∈ T, ∃ a ∈ values, φ s = a.eval α)

    {S : Scheme.{0}} {D : Atlas S}
    (i : Spec (CommRingCat.of R) ⟶ D.U) (u : Spec (CommRingCat.of qbar) ⟶ D.U)
    (hs : u = Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar E)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ i) :
    ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p →
      ∃ x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U,
        Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ x = x ∧
        Spec.map (CommRingCat.ofHom ι) ≫ u =
          Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ x := by
  intro p h ι g hg
  have hp := lt_of_le_of_lt hB h
  obtain ⟨ψ,hψ,hfix⟩ := intPadic_point l b p hp K E incl α c hc values ha ι φ hT hv
  have he := (badPrimeJoint_correct l b p hp K E incl α c hc values ha).2.1 ι
  have hE : g.val ∈ localGal E ι :=
    (localInertia_le_localGal_iff ι incl).mpr he ⟨hg,g.property⟩
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ i, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ i) (hfix ⟨g.val,hE⟩)
  · rw [hs]
    simp only [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ i) hψ.symm

#print axioms intPadic_anchor
end Bridge434.Cech.Datum.Frame
