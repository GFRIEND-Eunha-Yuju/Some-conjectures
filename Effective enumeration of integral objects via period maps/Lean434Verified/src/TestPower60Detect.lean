import TestPower60Cut
import TestPower60Support

/-! # Detection on the canonical tower over the *specified* closed point -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A)
    (I : Ideal A) (maxi : I.IsMaximal) (M : ModSh.{0,0,0} Z.𝒪)

theorem power_kill (n : ℕ) (s : A) (hs : s ∈ I ^ n) :
    (multiples f M (I ^ n)).quotient.smulEnd (f.spSections s) = 0 := by
  ext x : 2
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (multiples f M (I ^ n)).mkQ_surjective x z
  change (multiples f M (I ^ n)).quotient.smulEnd (f.spSections s) x ((multiples f M (I ^ n)).mkQ x a) = 0
  rw [smulEnd_apply, ← map_smul, ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  have h : (M.smulEnd (f.spSections s)).range ≤ multiples f M (I ^ n) :=
    le_iSup (fun t : ↥(I ^ n) ↦ (M.smulEnd (f.spSections t.val)).range) ⟨s,hs⟩
  exact h x ⟨a,rfl⟩

include maxi in
theorem power_support (n : ℕ) :
    {x : Z | Nontrivial ((multiples f M (I ^ n)).quotient x)} ⊆
      f ⁻¹' ({⟨I, maxi.isPrime⟩} : Set (Sp A)) := by
  exact support f I maxi _ fun s hs ↦ ⟨n, power_kill f I M n _ (Ideal.pow_mem_pow hs n)⟩

variable [IsNoetherianRing A] [IsNoetherian Z] [IsProjective f] (hm : M.FP)
include hm maxi

/-- A single lower bound works for all higher powers. In contrast to a claim
about reduction modulo `I`, this holds even when the closed fibre is nonflat. -/
theorem detect (j : ℤ) (a : M.H j)
    (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, (multiples f M (I ^ m)).mkQ.H j a ≠ 0 := by
  classical
  obtain ⟨S,hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have sp : Ideal.span (↑S : Set A) = I := hS
  have hs : ∀ s ∈ S, s ∈ I := fun s h ↦ sp ▸ Ideal.subset_span (s := (↑S : Set A)) h
  obtain ⟨N,_,q,hq,kill⟩ := cut_many f I maxi M hm j a ha S hs
  apply eventually_detect f q I S sp kill j a
  intro hzero
  let := N.scalar f.spSections
  exact maxi.ne_top ((Ideal.eq_top_iff_one _).mpr (hq 1 (by rw [hzero,smul_zero])))

#print axioms power_kill
#print axioms power_support
#print axioms detect
end Q478.Power60
