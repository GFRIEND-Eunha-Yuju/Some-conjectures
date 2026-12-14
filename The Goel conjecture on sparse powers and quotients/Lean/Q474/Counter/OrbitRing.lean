import Q474.Counter.OrbitAP

open AlgebraicGeometry CategoryTheory Q474.Geometry AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Counter
noncomputable section

variable (K : Type) [Field K] {α : Type} [Fintype α] {k : ℕ}
    (r : (Bool × Option α) ≃ Fin k)

private theorem orbit_kernel :
    RingHom.ker (torusPresentation K (Option α)) ≤
      RingHom.ker (MvPolynomial.eval₂Hom (orbitAP K r).eqns.base
        ((orbitAP K r).eqns.gen ∘ r)) := by
  rw [torusPresentation_kernel]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  rw [torusRelation,map_sub,map_mul,map_one,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',sub_eq_zero]
  exact (orbit_solves K r ..).mp (orbitAP K r).eqns.solves i

def orbitToAP : AddMonoidAlgebra K (Option α → ℤ) →+* (orbitAP K r).eqns.Ring :=
  (torusPresentation K (Option α)).liftOfSurjective (torusPresentation_surjective K (Option α))
    ⟨_,orbit_kernel K r⟩

theorem orbitToAP_eval (p : MvPolynomial (Bool × Option α) K) :
    orbitToAP K r (torusPresentation K (Option α) p) =
      p.eval₂ (orbitAP K r).eqns.base ((orbitAP K r).eqns.gen ∘ r) :=
  RingHom.liftOfSurjective_comp_apply ..

theorem orbitToAP_C (c : K) :
    orbitToAP K r (single 0 c) = (orbitAP K r).eqns.base c := by
  rw [← torusPresentation_C,orbitToAP_eval,MvPolynomial.eval₂_C]

theorem orbitToAP_X (i : Bool × Option α) :
    orbitToAP K r (torusPresentation K (Option α) (MvPolynomial.X i)) =
      (orbitAP K r).eqns.gen (r i) := by
  rw [orbitToAP_eval,MvPolynomial.eval₂_X]
  rfl

def orbitFromAP : (orbitAP K r).eqns.Ring →+* AddMonoidAlgebra K (Option α → ℤ) :=
  (orbitAP K r).eqns.lift singleZeroRingHom
    (fun j => torusPresentation K (Option α) (MvPolynomial.X (r.symm j))) (by
      apply (orbit_solves K r ..).mpr
      intro i
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,torusPresentation_pos,
        torusPresentation_neg,single_mul_single,add_neg_cancel,one_mul,AddMonoidAlgebra.one_def])

theorem orbitFromAP_gen (j : Fin k) :
    orbitFromAP K r ((orbitAP K r).eqns.gen j) =
      torusPresentation K (Option α) (MvPolynomial.X (r.symm j)) := by
  unfold orbitFromAP
  exact Eqns.lift_gen (orbitAP K r).eqns _ _ _ j

theorem orbitFromAP_comp : (orbitFromAP K r).comp (orbitToAP K r) = RingHom.id _ := by
  have h : ((orbitFromAP K r).comp (orbitToAP K r)).comp (torusPresentation K (Option α)) =
      torusPresentation K (Option α) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,RingHom.comp_apply,torusPresentation_C,orbitToAP_C,
        orbitFromAP,Eqns.lift_base]
      rfl
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,orbitToAP_X,orbitFromAP_gen]
      exact congrArg (fun j => torusPresentation K (Option α) (MvPolynomial.X j)) (r.symm_apply_apply i)
  apply RingHom.ext
  intro p
  obtain ⟨q,rfl⟩ := torusPresentation_surjective K (Option α) p
  exact DFunLike.congr_fun h q

theorem orbitToAP_comp : (orbitToAP K r).comp (orbitFromAP K r) = RingHom.id _ := by
  apply (orbitAP K r).eqns.hom_ext
  · apply RingHom.ext
    intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,orbitFromAP,Eqns.lift_base]
    exact orbitToAP_C K r c
  · funext j
    change orbitToAP K r (orbitFromAP K r ((orbitAP K r).eqns.gen j)) = _
    erw [orbitFromAP_gen,orbitToAP_X]
    exact congrArg (orbitAP K r).eqns.gen (r.apply_symm_apply j)

def orbitRingEquiv : AddMonoidAlgebra K (Option α → ℤ) ≃+* (orbitAP K r).eqns.Ring :=
  RingEquiv.ofBijective (orbitToAP K r) ⟨
    (show Function.LeftInverse (orbitFromAP K r) (orbitToAP K r) from
      fun x => DFunLike.congr_fun (orbitFromAP_comp K r) x).injective,
    (show Function.RightInverse (orbitFromAP K r) (orbitToAP K r) from
      fun x => DFunLike.congr_fun (orbitToAP_comp K r) x).surjective⟩

end
end Q474.Counter


