import ZeroInputRep

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace ZeroJoin
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_base_point :
    Can (ALL (U : Type) [CommRing U] (k : ℕ) (l : Fin k → U)
      (M : Type) [CommRing M] [ERep M] (x : U →+* M),
      letI := baseRep l
      ringOps M ⟶ₑ getE (fun j => x (l j)) ⟶ₑ getE x) := by
  eff_intro U _ k l M _ _ x
  letI := baseRep l
  eff_intro hm hx
  eff_change (ALL u : U, (FIND p : MvPolynomial (Fin k) ℤ,
    eval₂Hom (algebraMap ℤ U) l p = u) ⟶ₑ getE (x u))
  eff_intro u hu
  eff_obtain p hp := hu
  rw [← hp, map_eval₂Hom, show x.comp (algebraMap ℤ U) = Int.castRingHom M from
    Subsingleton.elim _ _]
  eff_change getE (eval₂ (Int.castRingHom M) (fun j => x (l j)) p)
  eff

theorem can_base_point_qbar :
    Can (ALL (U : Type) [CommRing U] (k : ℕ) (l : Fin k → U) (x : U →+* qbar),
      letI := baseRep l
      getE (fun j => x (l j)) ⟶ₑ getE x) := by
  eff_intro U _ k l x
  letI := baseRep l
  eff_intro hx
  eff_apply can_base_point U k l qbar x <;> eff

theorem can_base_point_nf :
    Can (ALL (U : Type) [CommRing U] (k : ℕ) (l : Fin k → U)
      (M : IntermediateField ℚ ℂ) [NumberField M] (x : U →+* M),
      letI := baseRep l
      getE (fun j => x (l j)) ⟶ₑ getE x) := by
  eff_intro U _ k l M _ x
  letI := baseRep l
  eff_intro hx
  eff_apply can_base_point U k l M x <;> eff

#print axioms can_base_point
#print axioms can_base_point_qbar
#print axioms can_base_point_nf
end ZeroJoin
