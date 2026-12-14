import Mathlib

/-!
# Q476. Ordered selection of a basis in each degree

Independence uses only finite subsets. Spanning uses the well-founded
order on keys, without any finiteness assumption on the degree fibers.
-/

namespace Q476.GeomPivotBasis

variable (K : Type*) [Field K] {E T Γ V : Type*} [LinearOrder T]
  [AddCommGroup V] [Module K V] (key : E → T) (deg : E → Γ) (v : E → V)

/-- A standard index contributes a new vector in its own degree. -/
def standard (e : E) : Prop :=
  v e ∉ Submodule.span K (v '' {f | deg f = deg e ∧ key f < key e})

/-- The span of all evaluations of degree d. -/
def piece (d : Γ) : Submodule K V :=
  Submodule.span K (v '' {e | deg e = d})

variable (d : Γ)

/-- In any finite relation, the largest index cannot be eliminated. -/
theorem standard_linearIndepOn (hkey : Function.Injective key) :
    LinearIndepOn K v {e | deg e = d ∧ standard K key deg v e} := by
  classical
  rw [linearIndepOn_iff_linearIndepOn_finset]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | h
    · rw [Finset.coe_empty]
      exact linearIndepOn_empty K v
    obtain ⟨e, he, hmax⟩ := s.exists_max_image key h
    have he' : deg e = d ∧ standard K key deg v e := hs he
    have hrest := ih (s.erase e) (Finset.erase_ssubset he)
      (fun _ hf => hs (Finset.mem_erase.mp hf).2)
    have hnot : v e ∉ Submodule.span K (v '' (↑(s.erase e) : Set E)) := by
      intro hmem
      apply he'.2
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
      have hf' : deg f = d ∧ standard K key deg v f := hs hf
      exact ⟨f, ⟨hf'.1.trans he'.1.symm, lt_of_le_of_ne (hmax f hf)
        (fun hEq => hne (hkey hEq))⟩, rfl⟩
    have hins := hrest.insert hnot
    rwa [← Finset.coe_insert, Finset.insert_erase he] at hins

variable [WellFoundedLT T]

/-- Reduction to standard indices stays inside the same degree. -/
theorem standard_span :
    Submodule.span K (Set.range fun e : {e // deg e = d ∧ standard K key deg v e} => v e.val) =
      piece K deg v d := by
  classical
  unfold piece
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    exact Submodule.subset_span ⟨e.val, e.property.1, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    change deg e = d at he
    have wf : WellFounded (fun a b : E => key a < key b) :=
      InvImage.wf key wellFounded_lt
    revert he
    induction e using wf.induction with
    | _ e ih =>
      intro he
      by_cases hs : standard K key deg v e
      · exact Submodule.subset_span ⟨⟨e, he, hs⟩, rfl⟩
      unfold standard at hs
      refine (Submodule.span_le.mpr ?_) (not_not.mp hs)
      rintro _ ⟨f, ⟨hf, hlt⟩, rfl⟩
      exact ih f hlt (hf.trans he)

/-- The actual vectors indexed by the standard exponents give a basis. -/
noncomputable def standardBasis (hkey : Function.Injective key) :
    Module.Basis {e // deg e = d ∧ standard K key deg v e} K (piece K deg v d) :=
  (Module.Basis.span (standard_linearIndepOn K key deg v d hkey).linearIndependent).map
    (LinearEquiv.ofEq _ _ (standard_span K key deg v d))

theorem standardBasis_apply (hkey : Function.Injective key)
    (e : {e // deg e = d ∧ standard K key deg v e}) :
    (standardBasis K key deg v d hkey e : V) = v e.val := by
  rw [standardBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

theorem finrank_piece (hkey : Function.Injective key) :
    Module.finrank K (piece K deg v d) =
      Nat.card {e // deg e = d ∧ standard K key deg v e} :=
  Module.finrank_eq_nat_card_basis (standardBasis K key deg v d hkey)

end Q476.GeomPivotBasis
