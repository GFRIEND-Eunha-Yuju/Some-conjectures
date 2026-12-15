import TwistEncode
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

def decodeTwist (z : Subtype (twistCheck e r)) : Twist K D x where
  arrow σ := (r (z.val (e.symm σ))).val
  source σ := by
    have h := z.property.2.1 (e.symm σ)
    unfold arrowSource at h
    rwa [Equiv.apply_symm_apply] at h
  target _ := (r _).property
  unit := by rw [z.property.1, Equiv.apply_symm_apply]
  cocycle σ τ := by
    have h := z.property.2.2 (e.symm σ) (e.symm τ)
    unfold arrowJoin at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.choose_spec

theorem twist_extensional {u v : Twist K D x} (h : u.arrow = v.arrow) : u = v := by
  cases u
  cases v
  simp only at h
  cases h
  rfl

def twistEquiv : Twist K D x ≃ Subtype (twistCheck e r) where
  toFun c := ⟨encodeTwist e r c, encodeTwist_valid e r c⟩
  invFun := decodeTwist e r
  left_inv c := by
    have h : (decodeTwist e r ⟨encodeTwist e r c, encodeTwist_valid e r c⟩).arrow = c.arrow := by
      funext σ
      change (r (encodeTwist e r c (e.symm σ))).val = _
      rw [encodeTwist_val, Equiv.apply_symm_apply]
    exact twist_extensional h
  right_inv z := by
    apply Subtype.ext
    funext i
    apply r.injective
    apply Subtype.ext
    change (r (encodeTwist e r (decodeTwist e r z) i)).val = _
    rw [encodeTwist_val]
    change (r (z.val (e.symm (e i)))).val = _
    rw [Equiv.symm_apply_apply]

#print axioms twistEquiv
end
end Bridge434.Cech

