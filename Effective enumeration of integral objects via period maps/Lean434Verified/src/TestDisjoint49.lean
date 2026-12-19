import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.NoetherianSpace

/-! A finite disjoint family with dense union, without irreducibility of the base. -/

open AlgebraicGeometry TopologicalSpace
set_option autoImplicit false

namespace Positive.TheoremSix.Disjoint49

/-- Maximize the union of finite disjoint families of good opens. Any nonempty open
missing this union meets `U` and hence supplies one more disjoint good open. -/
theorem exists_disjoint_dense (X : Scheme.{0}) [NoetherianSpace X]
    (U : X.Opens) (hd : Dense (U : Set X)) (P : X.Opens → Prop)
    (hl : ∀ x : X, x ∈ U → ∀ V : X.Opens, x ∈ V →
      ∃ W : X.Opens, x ∈ W ∧ W ≤ V ∧ W ≤ U ∧ P W) :
    ∃ (ι : Type) (_ : Finite ι) (W : ι → X.Opens),
      (∀ i, W i ≤ U ∧ P (W i)) ∧ Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
      Dense (↑(⨆ i, W i) : Set X) := by
  let S : Set X.Opens := {A | ∃ (ι : Type) (_ : Finite ι) (W : ι → X.Opens),
    (∀ i, W i ≤ U ∧ P (W i)) ∧ Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
    (⨆ i, W i) = A}
  have hS : S.Nonempty := by
    exact ⟨⊥, Empty, inferInstance, fun _ ↦ ⊥, fun i ↦ i.elim, fun {i} ↦ i.elim, by simp⟩
  obtain ⟨A, hmax⟩ := WellFoundedGT.exists_maximal (inferInstance : WellFoundedGT X.Opens) S hS
  obtain ⟨ι, hι, W, hW, hpair, rfl⟩ := hmax.1
  refine ⟨ι, hι, W, hW, hpair, dense_iff_inter_open.mpr ?_⟩
  intro O ho hne
  obtain ⟨x, hx, hxu⟩ := hd.inter_open_nonempty O ho hne
  obtain ⟨B, hxB, hBO, hBU, hP⟩ := hl x hxu ⟨O, ho⟩ hx
  by_contra hempty
  have hdis (i : ι) : Disjoint B (W i) := by
    rw [← Opens.coe_disjoint, Set.disjoint_left]
    exact fun y hy hyi ↦ hempty ⟨y, hBO hy, (le_iSup W i) hyi⟩
  let F (k : Option ι) : X.Opens := k.elim B W
  have hF : (⨆ k, F k) ∈ S := by
    refine ⟨Option ι, inferInstance, F, ?_, ?_, rfl⟩
    · intro k
      cases k with
      | none => exact ⟨hBU, hP⟩
      | some i => exact hW i
    · intro k l hkl
      cases k <;> cases l
      · exact (hkl rfl).elim
      · exact hdis _
      · exact (hdis _).symm
      · exact hpair (fun e ↦ hkl (congrArg some e))
  have hle : (⨆ i, W i) ≤ ⨆ k, F k := iSup_le fun i ↦ le_iSup F (some i)
  have hsub : B ≤ ⨆ i, W i := (le_iSup F none).trans (hmax.le_of_ge hF hle)
  exact hempty ⟨x, hx, hsub hxB⟩

#check exists_disjoint_dense
#print axioms exists_disjoint_dense

end Positive.TheoremSix.Disjoint49
