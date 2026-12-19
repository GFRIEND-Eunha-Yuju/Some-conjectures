import TestPower60AntiSection
import TestPower60AntiModel

/-! An anti-ample effective boundary from an ample unit locus which is principal.
No smoothness, extra generation or vanishing hypothesis is needed on the normal variety. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Filter OAI.NumberTheory.Transcendence
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Fraction60 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {U : Set W.scheme} {H : W.scheme.Line}

/-- Keep the specified ample line and section. For all large k we get the actual
Cartier divisor of f^k/s and both signs of its model, with reciprocal frames. -/
theorem eventually_anti_model (hw : W.IsNormal) {s : W.scheme.Raw} (hs : H.Reg s)
    (hu : ∀ x, IsUnit (s x) ↔ x ∈ U) (f : Γ(W.scheme, ⊤)) (hf : f ≠ 0)
    (hU : (W.scheme.basicOpen f : Set W.scheme) = U) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∃ (t : W.scheme.Raw) (E : WeilDivisor W.scheme)
        (I : W.scheme.IdealSheafData) (g : Frames W),
      (H⁻¹).Reg t ∧ s*t = W.scheme.rawOf ⊤ f ^ k ∧ (∀ x, t x ≠ 0) ∧
      Cut W E t I ∧ (I.support : Set W.scheme) = Uᶜ ∧
      Models W E g H⁻¹ ∧ (∀ x, value g t x = 1) ∧ Models W (-E) g⁻¹ H := by
  subst U
  filter_upwards [eventually_dual_section hs f hf hu] with k hk
  obtain ⟨hk,t,ht,hprod,hne,htu⟩ := hk
  obtain ⟨E,I,hc⟩ := cut_of_regular_section (W := W) ht hne
  obtain ⟨g,hg,val⟩ := models_of_cut hw ht hne hc
  have hi := hg.inv hw
  rw [inv_inv] at hi
  refine ⟨hk,t,E,I,g,ht,hprod,hne,hc,?_,hg,val,hi⟩
  ext x
  change x ∈ I.support ↔ x ∉ W.scheme.basicOpen f
  rw [I.mem_support_iff_stalk_ne_top,hc.stalk,ne_eq,Ideal.span_singleton_eq_top,htu]

/-- Direct endpoint for the principal open: effective on all primes, positive precisely
on the missing primes, and with exactly the stated support on *all* scheme points. -/
theorem anti_of_ampleUnit (hw : W.IsNormal) (ha : Scheme.AmpleUnit U)
    (f : Γ(W.scheme, ⊤)) (hf : f ≠ 0) (hU : (W.scheme.basicOpen f : Set W.scheme) = U) :
    ∃ (E : WeilDivisor W.scheme) (g : Frames W) (H : W.scheme.Line),
      (∀ F, 0 ≤ E F) ∧ (∀ F : PrimeDivisor W.scheme, 0 < E F ↔ F.1 ∉ U) ∧
      Models W (-E) g H ∧ H.IsAmple ∧
      ∀ x : W.scheme, x ∉ U ↔ ∃ F : PrimeDivisor W.scheme,
        0 < E F ∧ x ∈ closure ({F.1} : Set W.scheme) := by
  obtain ⟨H,s,hH,hs,hu⟩ := ha
  obtain ⟨_,_,t,E,I,g,_,_,_,hc,supp,_,_,hi⟩ := (eventually_anti_model hw hs hu f hf hU).exists
  have mem (x : W.scheme) : x ∈ I.support ↔ x ∉ U := by
    change x ∈ (I.support : Set W.scheme) ↔ _
    rw [supp]; rfl
  exact ⟨E,g⁻¹,H,hc.nonneg,fun F ↦ (cut_positive_iff hc F).trans (mem F.1),hi,hH,
    fun x ↦ (mem x).symm.trans (cut_support_iff hc x)⟩

/-- The moving term of a given Root, coupled to the actual model of -E. This
is independent of the numerical choice of perturbation parameter. -/
theorem anti_root_moving {D K B L E : WeilDivisor W.scheme} {m : ℕ}
    {r a b g : Frames W} {R A J : W.scheme.Line} (hw : W.IsNormal)
    (root : Root W D K B L m r a b R A J) (he : Models W (-E) g H) (ha : H.IsAmple)
    (n : ℕ) : Models W (n • L - E) (a^n * g) (A^n * H) ∧ (A^n * H).IsAmple := by
  rw [sub_eq_add_neg]
  refine ⟨(root.moving.pow hw n).mul he hw,?_⟩
  rw [mul_comm]
  exact ha.mul_globallyGenerated (root.gg.pow n)

#check anti_of_ampleUnit
#check anti_root_moving
#print axioms eventually_anti_model
#print axioms anti_of_ampleUnit
#print axioms anti_root_moving
end Q478.Power60
