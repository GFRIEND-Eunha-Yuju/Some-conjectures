import HamiltonAbsLadder
import HamiltonAbsZig
import HamiltonAbsPathChain
import HamiltonAbsGlue

namespace Q404

theorem robustGadget {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (x y : α) (B : Finset α) (k : ℕ) (ν τ γ : ℝ)
    (hxy : x ≠ y) (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : 2*τ ≤ γ)
    (hk : 1 ≤ (k:ℝ)*ν) (hb : (B.card:ℝ)+100*((k:ℝ)+2)^2 < ν*Fintype.card α)
    (ho : Robust E ν τ) (hi : Robust (flip E) ν τ) (hd : MinDegree E γ)
    (hd' : MinDegree (flip E) γ) :
    ∃ t S, x ≠ t ∧ Gadget E x y t S ∧ y ∈ S ∧ S.card ≤ 100*(k+2)^2 ∧ Disjoint (S \ {x,y}) B := by
  obtain ⟨S,h,c,a⟩ := robustZig E x y B k ν τ γ hxy hν hτ hγ hk (by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]) ho hi hd hd'
  have cap : S.card * (k+2) ≤ (4*k+2)*(k+2) := Nat.mul_le_mul_right _ c
  obtain ⟨t,W,g,hw,w,aw⟩ := buildZ (fun h₁ h₂ => h₁.glue h₂) h B k a (by
    intro p q hp F f
    refine robustChain E p q F k ν τ γ hp hν hτ hγ hk ?_ ho hd hd'
    have est : (F.card : ℝ) ≤ B.card + (4*(k:ℝ)+2)*(k+2) := by
      exact_mod_cast le_trans f (Nat.add_le_add_left cap B.card)
    nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  refine ⟨t,W,?_,g,hw,le_trans w (le_trans cap (by simp only [sq]; ring_nf; omega)),aw⟩
  intro he
  subst t
  obtain ⟨l,hl,he,hh,ht,_⟩ := g.1
  rw [← he, List.mem_toFinset] at hw
  cases l with
  | nil => simp at hw
  | cons a l =>
    simp at hh
    subst a
    cases l with
    | nil => simp at hw; exact hxy hw.symm
    | cons b l =>
      rw [List.nodup_cons] at hl
      apply hl.1
      apply List.mem_of_getLast?
      simpa using ht
end Q404


#print axioms Q404.robustGadget
