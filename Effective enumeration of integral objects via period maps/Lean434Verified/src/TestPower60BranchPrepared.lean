import TestPower60BranchTower

/-! # Preparing the original branch sections on a single auxiliary tower

The unit change of frame is performed in the sheaf of raw sections.  In
particular the resulting section cuts out the scheme pullback, not only its
support.  We have not taken roots of these sections yet. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000

variable {X Y : Scheme.{0}} {ι : Type} {f : X ⟶ Sp ℂ} {D : ι → X.IdealSheafData}
    {m : ℕ} {p : Y ⟶ X} {L : X.Line} {M : Y.Line} {s : X.Raw} {J : X.IdealSheafData}

lemma scale_section (reg : L.Reg s) (eq : ∀ x, J.stalk x = Ideal.span {s x})
    (e : (p.lineMap L).Isomorphic (M ^ m)) :
    ∃ t : Y.Raw, (M ^ m).Reg t ∧ ∀ y, (J.comap p).stalk y = Ideal.span {t y} := by
  obtain ⟨u,hu⟩ := LineBundle.isomorphic_iff.mp e
  refine ⟨u.val * p.rawMap s,?_,fun y ↦ ?_⟩
  · rw [← hu,LineBundle.reg_principalLine_mul]; exact reg.pull p
  · rw [stalk_comap,eq,Ideal.map_span,Set.image_singleton,Pi.mul_apply,
      Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp u.isUnit y)]
    rfl

variable [Fintype ι] {U : X.Line} {b : ι → ℕ} {a : X.Raw}

theorem Branch.prepare [IsProjective f] (h : Branch f U m D b a) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsFinite p ∧ Flat p ∧ Surjective p ∧
      IsProjective (p ≫ f) ∧ AuxTower f D m p ∧
      Branch (p ≫ f) (p.lineMap U) m (fun i ↦ (D i).comap p) b (p.rawMap a) ∧
      ∃ (M : ι → Y.Line) (t : ι → Y.Raw), ∀ i, (M i ^ m).Reg (t i) ∧
        ∀ y, ((D i).comap p).stalk y = Ideal.span {t i y} := by
  classical
  choose L s reg eq using fun i ↦ (h.snc.isCartier i).exists_line
  obtain ⟨Y,p,hp,fp,sp,pr,snc,tower,div⟩ :=
    aux_divide_finset h.snc (Nat.zero_lt_of_lt h.order) L Finset.univ
  choose M e using fun i ↦ div i (Finset.mem_univ i)
  choose t g using fun i ↦ scale_section (reg i) (eq i) (e i)
  exact ⟨Y,p,hp,fp,sp,pr,tower,h.pull snc,M,t,g⟩

#print axioms scale_section
#print axioms Branch.prepare
end Q478.Power60
