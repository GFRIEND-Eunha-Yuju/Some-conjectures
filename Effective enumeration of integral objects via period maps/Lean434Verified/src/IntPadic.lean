import BadPrimeJoint
import PadicAutomorphism
import InertiaExtend
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false


theorem intPadic_point (l : List (Coeff × List Coeff)) (b : ℕ)
    (p : Nat.Primes) (hp : badPrimeJointBound (l,b) < p.val)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E] (incl : K ≤ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff) (ha : (c,values) ∈ l)
    (ι : qbar →+* Qpbar p) {A : Type} [CommRing A] (φ : A →+* E)
    {S : Set A} (hS : Algebra.adjoin ℤ S = ⊤)
    (hv : ∀ s ∈ S, ∃ a ∈ values, φ s = a.eval α) :
    ∃ ψ : A →+* integers (Qpbar p),
      (algebraMap (integers (Qpbar p)) (Qpbar p)).comp ψ =
        ι.comp ((IntermediateField.inclusion (nf_le_qbar E)).toRingHom.comp φ) ∧
      ∀ g : localGal E ι, (inertiaMap g.val).comp ψ = ψ := by
  let j := (IntermediateField.inclusion (nf_le_qbar E)).toRingHom
  let f := (ι.comp j).comp φ
  let F : A →ₐ[ℤ] Qpbar p :=
    { f with commutes' := fun z => by simp }
  let B : Subalgebra ℤ (Qpbar p) :=
    { badRing p with algebraMap_mem' := fun z => intCast_mem (badRing p) z }
  have h : ∀ x, f x ∈ integers (Qpbar p) := by
    intro x
    apply mem_integers.mpr
    apply mem_badRing.mp
    change F x ∈ B
    refine Bridge434.Inertia.image_mem_of_generators F B hS ?_ x
    intro s hs
    obtain ⟨a,ha',he⟩ := hv s hs
    change (ι.comp j) (φ s) ∈ badRing p
    rw [he]
    exact mem_badRing.mpr ((badPrimeJoint_correct l b p hp K E incl α c hc values ha).2.2
      (ι.comp j) a ha')
  refine ⟨f.codRestrict (integers (Qpbar p)) h, rfl, ?_⟩
  intro g
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change g.val (ι (j (φ x))) = ι (j (φ x))
  have hfix := (mem_GK E).mp ((mem_localGal E ι).mp g.property) (j (φ x)) (φ x).property
  exact (resQ_apply ι g.val (j (φ x))).symm.trans (congrArg ι hfix)

#print axioms intPadic_point
end Q478.External

