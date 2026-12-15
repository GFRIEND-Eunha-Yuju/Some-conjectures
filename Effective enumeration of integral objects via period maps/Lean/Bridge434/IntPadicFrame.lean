import IntPadic
import FramePadic
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem intPadic_frame_fixed (l : List (Coeff × List Coeff)) (b : ℕ)
    (p : Nat.Primes) (hp : badPrimeJointBound (l,b) < p.val)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E] (incl : K ≤ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff) (ha : (c,values) ∈ l)
    (ι : qbar →+* Qpbar p) {R : Type} [CommRing R] (φ : R →+* E)
    {T : Set R} (hT : Algebra.adjoin ℤ T = ⊤)
    (hv : ∀ s ∈ T, ∃ a ∈ values, φ s = a.eval α)
    {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
    (i : Spec (CommRingCat.of R) ⟶ D.U)
    {y : Spec (CommRingCat.of (Qpbar p)) ⟶ S} (F : d.Frame y)
    (hs : F.anchor = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar E)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ i)
    (g : localGal K ι) (hg : g.val ∈ inertia p)
    (hy : Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom) ≫ y = y) :
    F.restrict (Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom)) hy = F := by
  obtain ⟨ψ,hψ,hfix⟩ := intPadic_point l b p hp K E incl α c hc values ha ι φ hT hv
  have he := (badPrimeJoint_correct l b p hp K E incl α c hc values ha).2.1 ι
  have hE : g.val ∈ localGal E ι :=
    (localInertia_le_localGal_iff ι incl).mpr he ⟨hg,g.property⟩
  refine padic_frame_fixed g.val hg (Spec.map (CommRingCat.ofHom ψ) ≫ i) ?_ F ?_ hy
  · rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ i) (hfix ⟨g.val,hE⟩)
  · rw [hs, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p)))), ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ i) hψ.symm

#print axioms intPadic_frame_fixed
end Bridge434.Cech.Datum.Frame

