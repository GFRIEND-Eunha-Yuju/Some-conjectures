import TestFraction60Product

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
    {f g j : Frames V} {R A J : V.scheme.Line}

/-- An actual OAI line root, with compatible rational frames on all three
lines. `J` carries the fixed boundary, `A` the moving linear system. -/
structure Root (V : ComplexVariety) (D K B L : WeilDivisor V.scheme) (m : ℕ)
    (f g j : Frames V) (R A J : V.scheme.Line) : Prop where
  root : Models V (D - K) f R
  moving : Models V L g A
  fixed : Models V B j J
  gg : A.GloballyGenerated
  power : R^m = J*A
  frames : f^m = j*g

theorem Cleared.root (h : Cleared V K M D P u m B L) (hn : V.IsNormal) [Smooth V.structural] :
    ∃ f g j R A J, Root V D K B L m f g j R A J := by
  obtain ⟨f,hf⟩ := charts_of_equations (smooth_equation V (D-K))
  obtain ⟨g,hg⟩ := charts_of_equations h.free.equations
  obtain ⟨R,hR⟩ := hf.model hn
  obtain ⟨A,hA⟩ := hg.model hn
  have hb := (hR.pow hn m).mul (hA.inv hn) hn
  rw [h.integral,add_assoc,add_neg_cancel,add_zero] at hb
  exact ⟨f,g,f^m*g⁻¹,R,A,R^m*A⁻¹,hR,hA,hb,hA.generated hn h.free,by simp,by simp⟩

/-- The same fixed global section works for every choice of point. The
moving section is a unit throughout a neighbourhood of the specified point.
Their product is a nonzero regular section of the actual m-th power. -/
theorem Root.section (r : Root V D K B L m f g j R A J)
    (h : Cleared V K M D P u m B L) (hn : V.IsNormal) :
    ∃ b : V.scheme.Raw, J.Reg b ∧ (∀ z, value j b z = 1) ∧ ∀ y : V.scheme,
      ∃ (U : V.scheme.Opens) (_ : y ∈ U) (a : V.scheme.Raw) (v : V.scheme.functionFieldˣ)
        (G : WeilDivisor V.scheme), A.Reg a ∧ (∀ z ∈ U, IsUnit (a z)) ∧
        (∀ z, value g a z = v.val) ∧ (R^m).Reg (b*a) ∧ b*a ≠ 0 ∧
        (∀ z, value (f^m) (b*a) z = v.val) ∧ (∀ E, 0 ≤ G E) ∧
        (∀ E : PrimeDivisor V.scheme, E.1 ∈ U → G E = 0) ∧
        m • (D - K) + principalDivisor V.scheme v = B + G := by
  have hb (E : PrimeDivisor V.scheme) :
      0 ≤ V.scheme.ord (1 : V.scheme.functionFieldˣ).val E.1 + B E := by
    have e := ord_pow V.scheme (1 : V.scheme.functionField) one_ne_zero 0 E.1
    simp only [pow_zero,Nat.cast_zero,zero_mul] at e
    rw [Units.val_one,e,zero_add]
    exact (h.bounds E).1
  obtain ⟨b,reg,one,_⟩ := r.fixed.section_of_ord hn 1 hb
  refine ⟨b,reg,one,fun y ↦ ?_⟩
  obtain ⟨U,hy,v,hv,ev⟩ := h.free y
  obtain ⟨a,ha,val,unit⟩ := r.moving.section_of_ord hn v hv
  have eq (z) : value (f^m) (b*a) z = v.val := by
    rw [r.frames,value_mul,one,val,Units.val_one,one_mul]
  refine ⟨U,hy,a,v,principalDivisor V.scheme v + L,ha,unit U ev,val,?_,?_,eq,?_,?_,?_⟩
  · rw [r.power]; exact reg.mul ha
  · intro hz
    have e := eq y
    rw [hz] at e
    exact v.ne_zero (by simpa [value] using e.symm)
  · intro E; rw [Finsupp.add_apply,principalDivisor_apply]; exact hv E
  · intro E he; rw [Finsupp.add_apply,principalDivisor_apply]; exact ev E he
  · rw [h.integral]; abel

def pullFrames (p : W.scheme ⟶ V.scheme) [IsDominant p] (f : Frames V) : Frames W :=
  fun z ↦ Units.map (functionFieldPullback p).toMonoidHom (f (p z))

/-- No reselection of root or moving line after finite étale pullback. -/
theorem Root.cover (r : Root V D K B L m f g j R A J) (hn : V.IsNormal) (hw : W.IsNormal)
    (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Root W (lift p D) (lift p K) (lift p B) (lift p L) m
      (pullFrames p f) (pullFrames p g) (pullFrames p j)
      (p.lineMap R) (p.lineMap A) (p.lineMap J) := by
  have := dominant p
  have eq : lift p (D-K) = lift p D - lift p K := by
    ext F; simp only [lift_apply,Finsupp.sub_apply]
  refine ⟨eq ▸ r.root.cover hn hw p,r.moving.cover hn hw p,r.fixed.cover hn hw p,r.gg.pull p,?_,?_⟩
  · rw [← map_pow,r.power,map_mul]
  · funext z
    have e := congrFun r.frames (p z)
    simp only [Pi.pow_apply,Pi.mul_apply] at e
    simp only [Pi.pow_apply,pullFrames,Pi.mul_apply,← map_pow,e,map_mul]

#print axioms Cleared.root
#print axioms Root.section
#print axioms Root.cover
end Q478.Fraction60
