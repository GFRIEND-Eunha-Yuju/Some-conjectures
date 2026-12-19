import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

open OAI.NumberTheory.Transcendence
namespace Positive

noncomputable def singleTwoEquiv : (Cx.single 0 (ZMod 2)).E 0 ≃ ZMod 2 where
  toFun := Cx.single.val
  invFun := Cx.single.mk 0
  left_inv := fun x => Cx.single.mk_val x
  right_inv := Cx.single.val_mk 0

instance singleTwoFinite (i : ℤ) : Finite ((Cx.single 0 (ZMod 2)).E i) :=
  Finite.of_injective (fun x : (Cx.single 0 (ZMod 2)).E i => Cx.single.val x)
    (fun _ _ h => Cx.single.ext h)

theorem connected_lc_two {X : Type} [TopologicalSpace X] {A : Type}
    (e : A ≃ ZMod 2) (h : Nonempty (LocallyConstant X A ≃ A)) : ConnectedSpace X := by
  classical
  obtain ⟨b⟩ := h
  letI : Finite A := Finite.of_injective e e.injective
  have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne zero_ne_one
  have hx : Nonempty X := by
    by_contra hempty
    apply hne
    apply b.symm.injective
    ext x
    exact (hempty ⟨x⟩).elim
  obtain ⟨x⟩ := hx
  have hs : Function.Surjective (fun a : A => b (LocallyConstant.const X a)) := by
    apply Finite.surjective_of_injective
    intro a c he
    exact congrArg (fun f : LocallyConstant X A => f x) (b.injective he)
  have hp : PreconnectedSpace X := by
    apply preconnectedSpace_iff_clopen.mpr
    intro U hu
    let f : LocallyConstant X A := ⟨fun y => if y ∈ U then e.symm 0 else e.symm 1, by
      intro V
      apply isOpen_iff_forall_mem_open.mpr
      intro y hy
      change (if y ∈ U then e.symm 0 else e.symm 1) ∈ V at hy
      by_cases hmem : y ∈ U
      · rw [if_pos hmem] at hy
        refine ⟨U, ?_, hu.isOpen, hmem⟩
        intro z hz
        change (if z ∈ U then e.symm 0 else e.symm 1) ∈ V
        rwa [if_pos hz]
      · rw [if_neg hmem] at hy
        refine ⟨Uᶜ, ?_, hu.isClosed.isOpen_compl, hmem⟩
        intro z hz
        change (if z ∈ U then e.symm 0 else e.symm 1) ∈ V
        rwa [if_neg (show z ∉ U from hz)]⟩
    obtain ⟨a, ha⟩ := hs (b f)
    have he (y : X) : a = if y ∈ U then e.symm 0 else e.symm 1 :=
      congrArg (fun g : LocallyConstant X A => g y) (b.injective ha)
    by_cases hzero : a = e.symm 0
    · right
      apply Set.eq_univ_of_forall
      intro y
      by_contra hy
      exact hne (hzero.symm.trans ((he y).trans (if_neg hy)))
    · left
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      exact hzero ((he y).trans (if_pos hy))
  exact { hp with toNonempty := ⟨x⟩ }

end Positive
