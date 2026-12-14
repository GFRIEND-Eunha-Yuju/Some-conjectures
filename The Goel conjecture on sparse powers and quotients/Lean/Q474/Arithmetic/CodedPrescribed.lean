import Q474.Arithmetic.PrescribedTrial
import Q474.Arithmetic.CodedContent

/-! Original stack inputs plus the chosen class and the coefficients
of the prescribed polynomial in the class parameter. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
universe u

abbrev PrescribedInput := QuotientInput × ℕ × List Code

structure PrescribedPair (input : PrescribedInput) where
  p : CodedPair.{u} input.1
  q : List p.K
  hq : List.Forall₂ (Represents p.a) input.2.2 q
  hn : listPolynomial q ≠ 0

def PrescribedResult (input : PrescribedInput) (s : PrescribedPair input) (v : Option ℕ) : Prop :=
  let F := clearedTerms (decodedTerms s.p.F) 1 input.2.1
  let G := clearedTerms (decodedTerms s.p.G) 1 input.2.1
  (G = [] ∧ v = none) ∨
    (G ≠ [] ∧ ∃ n, v = some n ∧ PrescribedAnswer F G (listPolynomial s.q) n)

theorem effective_prescribed :
    Can (INPUT input : PrescribedInput, ALL s : PrescribedPair.{u} input,
      FIND v : Option ℕ, PrescribedResult input s v) := by
  eff_intro input s
  let : ERep s.p.K := fieldRep s.p.a
  eff_have : fieldOps s.p.K
  · eff_apply effective_ops s.p.K s.p.a
  eff_have : decEqE s.p.K
  · eff_apply effective_decEq s.p.K s.p.a input.1.1 s.p.hr
    eff
  eff_have : getE s.p.a
  · eff_apply effective_read s.p.K s.p.a [0] _ (gen s.p.a)
    eff
  eff_have : getE s.p.F
  · eff_apply effective_read_series s.p.K s.p.a input.1.2.2.1 _ s.p.hf
    eff
  eff_have : getE s.p.G
  · eff_apply effective_read_series s.p.K s.p.a input.1.2.2.2 _ s.p.hg
    eff
  eff_have : getE (decodedTerms s.p.F)
  · eff_apply effective_decodedTerms s.p.K s.p.F <;> eff
  eff_have : getE (decodedTerms s.p.G)
  · eff_apply effective_decodedTerms s.p.K s.p.G <;> eff
  have he := s.p.hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ s.p.a).mp s.p.hgen)
  eff_have : getE (clearedTerms (decodedTerms s.p.F) 1 input.2.1)
  · eff_apply effective_cleared s.p.K input.1.1 _ _ _ he <;> eff
  eff_have : getE (clearedTerms (decodedTerms s.p.G) 1 input.2.1)
  · eff_apply effective_cleared s.p.K input.1.1 _ _ _ he <;> eff
  eff_cases h : clearedTerms (decodedTerms s.p.G) 1 input.2.1 = []
  · eff
  · eff_use none
    · eff
    · exact Or.inl ⟨h,rfl⟩
  eff_have : getE s.q
  · eff_apply effective_read_list s.p.K s.p.a input.2.2 _ s.hq
    eff
  eff_have : INPUT xs : List s.p.K, getE (listPolynomial xs)
  · eff_list_induction c cs ih
    · rw [listPolynomial]
      eff
    · rw [listPolynomial]
      eff
  eff_obtain n hn := effective_prescribed_answer s.p.K s.p.a input.1.1
    (clearedTerms (decodedTerms s.p.F) 1 input.2.1)
    (clearedTerms (decodedTerms s.p.G) 1 input.2.1) (listPolynomial s.q)
    s.p.hgen s.p.ha s.p.hr s.hn h (cleared_pair_models _ _ 1 input.2.1)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use some n
  · eff
  · exact Or.inr ⟨h,n,rfl,hn⟩

theorem coded_prescribed :
    ∃ f : PrescribedInput → Part (Option ℕ), Partrec f ∧
      ∀ input (s : PrescribedPair.{u} input), ∃ v ∈ f input, PrescribedResult input s v :=
  (can_param_iff_partrec PrescribedPair PrescribedResult).mp effective_prescribed

end
end Q474.Arithmetic.StackField
