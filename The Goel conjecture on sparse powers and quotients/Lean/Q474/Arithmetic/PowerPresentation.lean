import Q474.Arithmetic.PowerPolynomial
import Q474.Arithmetic.PowerTail

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_power_coordinates :
    Can (INPUT u : PisotInput, ALL _ : PowerInstance u,
      FIND t : BasisReport, originalCoordinates u = Part.some t) := by
  apply (can_param_iff_partrec PowerInstance
    (fun u _ t => originalCoordinates u = Part.some t)).mpr
  refine ⟨originalCoordinates,originalCoordinates_partrec,?_⟩
  intro u p
  obtain ⟨t,ht,_⟩ := powerCoordinates_correct p.hgen p.ha p.hr p.hd p.hf p.hne p.hsimple
  exact ⟨t,Part.eq_some_iff.mp ht,ht⟩

theorem PowerInstance.coordinates {u : PisotInput} (p : PowerInstance u)
    {t : BasisReport} (ht : originalCoordinates u = Part.some t) :
    ∃ y : Fin t.1.2.length → p.Kˣ,
      t.1.2.map (Rational.eval p.a) = List.ofFn (fun i => (y i : p.K)) ∧
      Function.Injective (basisCharacter y) ∧
      (∀ z : Fin t.1.2.length → ℤ, z ≠ 0 →
        Function.Injective (fun m : ℕ => (∏ i, (y i : p.K) ^ z i) ^ m)) ∧
      (∀ g, ∃ b : p.Kˣ, basisCharacter y g = b ^ autoStep u.1 u.2.1) ∧
      ∀ r m : ℕ, orbitEval (RingHom.id p.K) ((Units.coeHom p.K).comp (basisCharacter y)) m
        (AddMonoidAlgebra.toMultiplicative p.K (Fin t.1.2.length → ℤ)
          (powerPolynomial t.1.2.length r t.1.1 t.2 p.F)) =
          seriesValue p.F (autoStep u.1 u.2.1 * m + r) := by
  obtain ⟨s,hs,k,y,hy,hi,hind,hl,he⟩ := powerCoordinates_correct
    p.hgen p.ha p.hr p.hd p.hf p.hne p.hsimple
  have hst : s = t := Part.some_inj.mp (hs.symm.trans ht)
  subst s
  have hk : t.1.2.length = k := by simpa using congrArg List.length hy
  subst k
  refine ⟨y,hy,hi,hind,hl,fun r m => ?_⟩
  rw [powerPolynomial_eq]
  exact he r m

end
end Q474.Arithmetic.StackField

