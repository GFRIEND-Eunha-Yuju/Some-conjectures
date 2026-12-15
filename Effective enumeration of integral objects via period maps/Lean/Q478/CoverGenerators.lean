import Mathlib

namespace Q478.Cover

variable {I A G : Type*} {J : I → Type*} [Group G]
variable (localGen : ∀ i : I, J i → G) (arrow : A → G)

/-- Words after identifying chart frames by chosen chains. The geometric
    decomposition of a lifted loop into these steps is an external input. -/
inductive TransportWord : G → Prop where
  | unit : TransportWord 1
  | chart (i : I) (g : G) (h : g ∈ Subgroup.closure (Set.range (localGen i))) :
      TransportWord g
  | moved (i j : I) (a : A) (g h : G)
      (hg : g ∈ Subgroup.closure (Set.range (localGen i)))
      (hh : h ∈ Subgroup.closure (Set.range (localGen j))) :
      TransportWord (g * arrow a * h⁻¹)
  | representative (a : A) : TransportWord (arrow a)
  | compose (g h : G) : TransportWord g → TransportWord h → TransportWord (g * h)
  | reverse (g : G) : TransportWord g → TransportWord g⁻¹

def transportSubgroup : Subgroup G where
  carrier := {g | TransportWord localGen arrow g}
  one_mem' := TransportWord.unit
  mul_mem' := fun {g h} => TransportWord.compose g h
  inv_mem' := fun {g} => TransportWord.reverse g

theorem transportWord_finite_generators [Finite I] [∀ i, Finite (J i)] [Finite A] :
    ∃ S : Set G, S.Finite ∧ ∀ g, TransportWord localGen arrow g ↔ g ∈ Subgroup.closure S := by
  let S := Set.range (fun p : Sigma J => localGen p.1 p.2) ∪ Set.range arrow
  refine ⟨S, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  have chart_le (i : I) : Subgroup.closure (Set.range (localGen i)) ≤ Subgroup.closure S := by
    apply (Subgroup.closure_le (Subgroup.closure S)).mpr
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure (Or.inl ⟨⟨i, j⟩, rfl⟩)
  have rep (a : A) : arrow a ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  intro g
  constructor
  · intro w
    induction w with
    | unit => exact (Subgroup.closure S).one_mem
    | chart i _ hg => exact chart_le i hg
    | moved i j a _ _ hg hh =>
      exact mul_mem (mul_mem (chart_le i hg) (rep a)) (inv_mem (chart_le j hh))
    | representative a => exact rep a
    | compose _ _ _ _ ih ik => exact mul_mem ih ik
    | reverse _ _ ih => exact inv_mem ih
  · have le : Subgroup.closure S ≤ transportSubgroup localGen arrow := by
      apply (Subgroup.closure_le (transportSubgroup localGen arrow)).mpr
      rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨a, rfl⟩)
      · exact TransportWord.chart i _ (Subgroup.subset_closure ⟨j, rfl⟩)
      · exact TransportWord.representative a
    exact fun h => le h

end Q478.Cover
