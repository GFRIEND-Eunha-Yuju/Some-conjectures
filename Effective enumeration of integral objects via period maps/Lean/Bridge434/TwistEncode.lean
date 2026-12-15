import TwistTable
import CechTwist
open AlgebraicGeometry CategoryTheory Q478.External
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {n m : ℕ}
  (e : Fin n ≃ (M ≃ₐ[K] M))
  (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})

def arrowSource (i : Fin n) (a : Fin m) : Prop :=
  (r a).val ≫ D.s = Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ x

def arrowJoin (i : Fin n) (a b c : Fin m) : Prop :=
  ∃ h : (Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ (r b).val) ≫ D.t =
      (r a).val ≫ D.s,
    (r c).val = D.join (Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ (r b).val) (r a).val h

def twistCheck : (Fin n → Fin m) → Prop :=
  validTwist (e.symm 1) (fun i j => e.symm (e i * e j))
    (r.symm ⟨x ≫ D.unit, by simp⟩) (arrowSource e r) (arrowJoin e r)

def encodeTwist (c : Twist K D x) (i : Fin n) : Fin m :=
  r.symm ⟨c.arrow (e i), c.target _⟩

theorem encodeTwist_val (c : Twist K D x) (i : Fin n) :
    (r (encodeTwist e r c i)).val = c.arrow (e i) := by
  simp [encodeTwist]

theorem encodeTwist_valid (c : Twist K D x) : twistCheck e r (encodeTwist e r c) := by
  refine ⟨?_, ?_, ?_⟩
  · apply r.injective
    apply Subtype.ext
    rw [encodeTwist_val, Equiv.apply_symm_apply, c.unit, Equiv.apply_symm_apply]
  · intro i
    unfold arrowSource
    rw [encodeTwist_val, c.source]
  · intro i j
    unfold arrowJoin
    refine ⟨by rw [Category.assoc, (r _).property, encodeTwist_val, c.source], ?_⟩
    rw [encodeTwist_val, Equiv.apply_symm_apply, c.cocycle]
    apply Datum.join_congr
    · rw [encodeTwist_val]
    · rw [encodeTwist_val]

#print axioms encodeTwist_valid
end
end Bridge434.Cech
