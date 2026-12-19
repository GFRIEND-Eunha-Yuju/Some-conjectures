import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import Mathlib.AlgebraicGeometry.FunctionField

/-! Clearing a section on a principal open, without changing its line bundle. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry Filter OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

variable {X : Scheme.{0}} [IsIntegral X]

/-- A nonzero global function has nonzero germ at every point, not just on its unit locus. -/
lemma anti_raw_ne_zero (f : Γ(X, ⊤)) (hf : f ≠ 0) (x : X) : X.rawOf ⊤ f x ≠ 0 := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨x,trivial⟩⟩
  have h : X.germToFunctionField ⊤ f ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective _)).mpr hf
  rw [X.rawOf_apply f (show x ∈ (⊤ : X.Opens) from trivial)]
  intro hz
  rw [← X.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.Opens) from trivial) f] at h
  exact h ((congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hz).trans (map_zero _))

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- For all large k the reciprocal on D(f) extends after multiplication by f^k.
It vanishes precisely off D(f), and the product identity holds over all of X. -/
theorem eventually_dual_section {H : X.Line} {s : X.Raw} (hs : H.Reg s)
    (f : Γ(X, ⊤)) (hf : f ≠ 0) (hu : ∀ x, IsUnit (s x) ↔ x ∈ X.basicOpen f) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∃ t : X.Raw, (H⁻¹).Reg t ∧ s*t = X.rawOf ⊤ f ^ k ∧
      (∀ x, t x ≠ 0) ∧ (∀ x, IsUnit (t x) ↔ x ∈ X.basicOpen f) := by
  let a := X.rawOf ⊤ f
  have ha : (1 : X.Line).Reg a := fun x ↦ (X.regOn_rawOf ⊤ f x trivial).line
  have op : X.unitOpen a = X.basicOpen f := X.unitOpen_rawOf ⊤ f
  let u := LineBundle.unitize s
  have hi : (H⁻¹).RegOn (X.unitOpen a) (u⁻¹).val := by
    intro x hx
    exact ((hs x).unitize ((hu x).mpr (op ▸ hx))).inv
  filter_upwards [eventually_gt_atTop 0, ha.eventually_extend hi] with k hk h
  obtain ⟨t,ht,he,hopen⟩ := h
  rw [one_pow,one_mul] at ht
  have hr := hs.mul ht
  rw [mul_inv_cancel] at hr
  have hp := ha.pow k
  rw [one_pow] at hp
  have prod : s*t = a^k := by
    obtain ⟨n,hn⟩ := ha.kill (hr.sub hp) (by
      intro x hx
      have ux : u.val x = s x := LineBundle.unitize_apply ((hu x).mpr (op ▸ hx))
      have eq : u.val x * (u⁻¹).val x = 1 := congrFun u.mul_inv x
      rw [Pi.sub_apply,Pi.mul_apply,he x hx,Pi.pow_apply,mul_left_comm,← ux,eq,mul_one,sub_self])
    funext x
    let : IsDomain (X.Os x) := inferInstanceAs (IsDomain (X.presheaf.stalk x))
    have e := congrFun hn x
    rw [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.zero_apply] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (anti_raw_ne_zero f hf x)))
  refine ⟨hk,t,ht,prod,fun x hx ↦ ?_,fun x ↦ ?_⟩
  · let : IsDomain (X.Os x) := inferInstanceAs (IsDomain (X.presheaf.stalk x))
    have e := congrFun prod x
    rw [Pi.mul_apply,hx,mul_zero,Pi.pow_apply] at e
    exact pow_ne_zero k (anti_raw_ne_zero f hf x) e.symm
  · rw [← ht.mem_unitOpen,hopen,op]
    rw [Scheme.unitOpen_eq_top.mpr (u⁻¹).isUnit,inf_top_eq]

#print axioms anti_raw_ne_zero
#print axioms eventually_dual_section
end Q478.Power60
