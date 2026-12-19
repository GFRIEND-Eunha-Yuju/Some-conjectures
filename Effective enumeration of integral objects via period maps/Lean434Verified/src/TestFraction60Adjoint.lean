import TestFraction60Root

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

variable {V W : ComplexVariety} {K M D B L : WeilDivisor V.scheme}
    {P : RationalWeilDivisor V.scheme} {m : ℕ} {u : ℚ}
    {f g j k : Frames V} {R A J H : V.scheme.Line}

theorem Root.adjoint (r : Root V D K B L m f g j R A J) (hn : V.IsNormal)
    (hk : Models V K k H) : Models V D (k*f) (H*R) := by
  have h := hk.mul r.root hn
  rwa [add_sub_cancel] at h

lemma value_pull (p : W.scheme ⟶ V.scheme) [IsDominant p] (s : V.scheme.Raw) (z : W.scheme) :
    value (pullFrames p f) (p.rawMap s) z = functionFieldPullback p (value f s (p z)) := by
  rw [value,value,map_mul,map_inv₀,functionFieldPullback_stalk]
  rfl

/-- Pull the very same section back (no Bertini choice on the cover).
The full order formula, including the moving part and its avoidance on the
preimage of the neighbourhood, holds for every finite étale cover. -/
theorem Root.section_cover (r : Root V D K B L m f g j R A J)
    (h : Cleared V K M D P u m B L) (hn : V.IsNormal) (y : V.scheme) :
    ∃ (U : V.scheme.Opens) (_ : y ∈ U) (s : V.scheme.Raw) (v : V.scheme.functionFieldˣ)
        (G : WeilDivisor V.scheme), (R^m).Reg s ∧ s ≠ 0 ∧ (∀ z, value (f^m) s z = v.val) ∧
        (∀ E, 0 ≤ G E) ∧ (∀ E : PrimeDivisor V.scheme, E.1 ∈ U → G E = 0) ∧
        m • (D - K) + principalDivisor V.scheme v = B + G ∧
        ∀ {W : ComplexVariety}, W.IsNormal → ∀ (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p],
          letI := dominant p
          let w := Units.map (functionFieldPullback p).toMonoidHom v
          ((p.lineMap R)^m).Reg (p.rawMap s) ∧ p.rawMap s ≠ 0 ∧
          (∀ z, value ((pullFrames p f)^m) (p.rawMap s) z = w.val) ∧
          (∀ F, 0 ≤ lift p G F) ∧ (∀ F : PrimeDivisor W.scheme, F.1 ∈ p ⁻¹ᵁ U → lift p G F = 0) ∧
          m • (lift p D - lift p K) + principalDivisor W.scheme w = lift p B + lift p G := by
  obtain ⟨b,_,_,move⟩ := r.section h hn
  obtain ⟨U,hy,a,v,G,_,_,_,reg,ne,val,eff,off,eq⟩ := move y
  refine ⟨U,hy,b*a,v,G,reg,ne,val,eff,off,eq,?_⟩
  intro W hw p _ _
  have := dominant p
  let w := Units.map (functionFieldPullback p).toMonoidHom v
  have pw : (pullFrames p f)^m = pullFrames p (f^m) := by
    funext z
    simp only [Pi.pow_apply,pullFrames,map_pow]
  have ev (z : W.scheme) : value ((pullFrames p f)^m) (p.rawMap (b*a)) z = w.val := by
    rw [pw,value_pull,val]
    rfl
  refine ⟨by rw [← map_pow]; exact reg.pull p,?_,ev,fun F ↦ eff (down p F),
    fun F hF ↦ off (down p F) hF,?_⟩
  · intro hz
    have e := ev (genericPoint W.scheme)
    rw [hz] at e
    exact w.ne_zero (by simpa [value] using e.symm)
  · ext F
    have e := DFunLike.congr_fun eq (down p F)
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,principalDivisor_apply,
      lift_apply] at e ⊢
    rw [show w.val = functionFieldPullback p v.val from rfl,ord_etale hn hw p F _ v.ne_zero]
    exact e

#print axioms Root.adjoint
#print axioms value_pull
#print axioms Root.section_cover
end Q478.Fraction60
