import TestHigher52MovingCut

/-! Replacing generated entries of a mixed intersection by larger generated
lines. The difference itself is only effective, not necessarily generated. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d D : ℕ} {B M H : X.Line}
variable [IsIntegral X] [IsProjective π] [Smooth π]

/-- Only the untouched factors need to be generated for a single replacement. -/
theorem cutInt_mono_of_eff (hp : Numerical.Pure π (d+1)) {xs : List X.Line}
    (hx : xs.length = d) (ha : ∀ A ∈ xs, A.GloballyGenerated) (hEff : Eff (B/M)) :
    cutInt π (M::xs) ≤ cutInt π (B::xs) := by
  have h := cutInt_nonneg_of_eff hp hx ha hEff
  rwa [cutInt_div hp hx,sub_nonneg] at h

/-- Replace a whole block in the presence of arbitrary other generated factors. -/
theorem cutInt_replicate_mono_of_eff (hp : Numerical.Pure π D) (n : ℕ) (xs : List X.Line)
    (hx : n + xs.length = D) (ha : ∀ A ∈ xs, A.GloballyGenerated)
    (hB : B.GloballyGenerated) (hM : M.GloballyGenerated) (hEff : Eff (B/M)) :
    cutInt π (List.replicate n M ++ xs) ≤ cutInt π (List.replicate n B ++ xs) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    have hp' : Numerical.Pure π (n + xs.length + 1) := by
      rwa [show n + xs.length + 1 = D by omega]
    have h₁ : cutInt π (M::(List.replicate n M ++ xs)) ≤
        cutInt π (B::(List.replicate n M ++ xs)) := by
      refine cutInt_mono_of_eff hp' (by simp) ?_ hEff
      intro A hA
      rcases List.mem_append.mp hA with h|h
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
        exact hM
      · exact ha A h
    have h₂ := ih (B::xs) (by rw [List.length_cons]; omega) (by
      intro A hA
      rcases List.mem_cons.mp hA with rfl|h
      · exact hB
      · exact ha A h)
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    refine h₁.trans ?_
    rw [cutInt_perm hp (by simp; omega) (perm_front B (List.replicate n M) xs),
      cutInt_perm hp (by simp; omega) (perm_front B (List.replicate n B) xs)]
    exact h₂

theorem mixedCut_mono_of_eff (hp : Numerical.Pure π (d+1))
    (hB : B.GloballyGenerated) (hM : M.GloballyGenerated) (hH : H.GloballyGenerated)
    (hEff : Eff (B/M)) : mixedCut π d M H ≤ mixedCut π d B H := by
  exact cutInt_replicate_mono_of_eff hp d [H] rfl (by simpa using hH) hB hM hEff

theorem selfCut_mono_of_eff (hp : Numerical.Pure π D)
    (hB : B.GloballyGenerated) (hM : M.GloballyGenerated) (hEff : Eff (B/M)) :
    selfCut π D M ≤ selfCut π D B := by
  simpa only [selfCut,List.append_nil] using
    cutInt_replicate_mono_of_eff hp D [] rfl (by simp) hB hM hEff

#print axioms cutInt_mono_of_eff
#print axioms cutInt_replicate_mono_of_eff
#print axioms mixedCut_mono_of_eff
#print axioms selfCut_mono_of_eff
end Positive.Active.Deng.Higher52
end
