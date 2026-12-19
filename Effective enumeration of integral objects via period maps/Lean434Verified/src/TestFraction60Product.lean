import TestFraction60Line

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open Filter Topology

variable {V W : ComplexVariety} {D C : WeilDivisor V.scheme} {f g : Frames V} {H J : V.scheme.Line}

lemma value_mul (f g : Frames V) (s t : V.scheme.Raw) (x : V.scheme) :
    value (f*g) (s*t) x = value f s x * value g t x := by
  simp only [value,Pi.mul_apply,Units.val_mul,map_mul,mul_inv]
  ring

lemma value_pow (f : Frames V) (s : V.scheme.Raw) (m : ℕ) (x : V.scheme) :
    value (f^m) (s^m) x = value f s x ^ m := by
  simp only [value,Pi.pow_apply,Units.val_pow_eq_pow_val,map_pow,inv_pow,mul_pow]

lemma value_inv (f : Frames V) (s : V.scheme.Rawˣ) (x : V.scheme) :
    value f⁻¹ (s⁻¹).val x = (value f s.val x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← value_mul,inv_mul_cancel,Units.inv_mul]
  simp [value]

namespace Models

theorem mul (h : Models V D f H) (i : Models V C g J) (hn : V.IsNormal) :
    Models V (D + C) (f*g) (H*J) := by
  have charts : Charts V (D + C) (f*g) := by
    intro x
    obtain ⟨U,hx,hu⟩ := h.charts x
    obtain ⟨W,hy,hw⟩ := i.charts x
    refine ⟨U ⊓ W,⟨hx,hy⟩,fun E he ↦ ?_⟩
    rw [Pi.mul_apply,Units.val_mul,V.scheme.ord_mul (f x).ne_zero (g x).ne_zero,
      hu E he.1,hw E he.2,Finsupp.add_apply]
  obtain ⟨A,ha⟩ := charts.model hn
  suffices H * J = A from this.symm ▸ ha
  apply LineBundle.ext_frame
  intro x
  obtain ⟨u,hu⟩ := H.exists_frame' x
  obtain ⟨v,hv⟩ := J.exists_frame' x
  refine ⟨u*v,hu.mul hv,(ha.regular x _).mpr ?_⟩
  filter_upwards [(h.regular x _).mp hu,(i.regular x _).mp hv] with y hy hy'
  rw [Units.val_mul,value_mul,value_mul,hy,hy']

theorem pow (h : Models V D f H) (hn : V.IsNormal) (m : ℕ) :
    Models V (m • D) (f^m) (H^m) := by
  have charts : Charts V (m • D) (f^m) := by
    intro x
    obtain ⟨U,hx,hu⟩ := h.charts x
    refine ⟨U,hx,fun E he ↦ ?_⟩
    rw [Pi.pow_apply,Units.val_pow_eq_pow_val,ord_pow _ _ (f x).ne_zero,hu E he,
      Finsupp.smul_apply,nsmul_eq_mul]
  obtain ⟨A,ha⟩ := charts.model hn
  suffices H ^ m = A from this.symm ▸ ha
  apply LineBundle.ext_frame
  intro x
  obtain ⟨u,hu⟩ := H.exists_frame' x
  refine ⟨u^m,by rw [Units.val_pow_eq_pow_val]; exact hu.pow m,(ha.regular x _).mpr ?_⟩
  filter_upwards [(h.regular x _).mp hu] with y hy
  rw [Units.val_pow_eq_pow_val,value_pow,value_pow,hy]

theorem inv (h : Models V D f H) (hn : V.IsNormal) : Models V (-D) f⁻¹ H⁻¹ := by
  have charts : Charts V (-D) f⁻¹ := by
    intro x
    obtain ⟨U,hx,hu⟩ := h.charts x
    refine ⟨U,hx,fun E he ↦ ?_⟩
    rw [Pi.inv_apply,Units.val_inv_eq_inv_val,ord_inv _ _ (f x).ne_zero,hu E he,Finsupp.neg_apply]
  obtain ⟨A,ha⟩ := charts.model hn
  suffices H⁻¹ = A from this.symm ▸ ha
  apply LineBundle.ext_frame
  intro x
  obtain ⟨u,hu⟩ := H.exists_frame' x
  refine ⟨u⁻¹,hu.inv,(ha.regular x _).mpr ?_⟩
  filter_upwards [(h.regular x _).mp hu] with y hy
  rw [value_inv,value_inv,hy]

/-- The line is the actual OAI pullback of the line downstairs, and its
local frames are obtained by the same function field embedding. -/
theorem cover (h : Models V D f H) (hn : V.IsNormal) (hw : W.IsNormal)
    (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Models W (lift p D) (fun z ↦ Units.map (functionFieldPullback p).toMonoidHom (f (p z)))
      (p.lineMap H) := by
  have := dominant p
  let b : Frames W := fun z ↦ Units.map (functionFieldPullback p).toMonoidHom (f (p z))
  have charts : Charts W (lift p D) b := by
    intro z
    obtain ⟨U,hu,eq⟩ := h.charts (p z)
    exact ⟨p ⁻¹ᵁ U,hu,pull_eqn V W hn hw p D U (f (p z)) eq⟩
  have val (s : V.scheme.Raw) (z : W.scheme) : value b (p.rawMap s) z =
      functionFieldPullback p (value f s (p z)) := by
    rw [value,value,map_mul,map_inv₀,functionFieldPullback_stalk]
    rfl
  obtain ⟨A,ha⟩ := charts.model hw
  suffices p.lineMap H = A from this.symm ▸ ha
  apply LineBundle.ext_frame
  intro z
  obtain ⟨u,hu⟩ := H.exists_frame' (p z)
  refine ⟨Units.map p.rawMap.toMonoidHom u,hu.pull p z,(ha.regular z (p.rawMap u.val)).mpr ?_⟩
  filter_upwards [p.continuous.continuousAt.eventually ((h.regular (p z) _).mp hu)] with y hy
  rw [val,val,hy]

end Models

#print axioms Models.mul
#print axioms Models.pow
#print axioms Models.inv
#print axioms Models.cover
end Q478.Fraction60
