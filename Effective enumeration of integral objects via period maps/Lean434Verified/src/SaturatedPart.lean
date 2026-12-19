import PathAction

/-! # Positive-dimensional minimal saturated clopen parts

Saturation means that the two endpoints of each arrow have the same membership.
The choice of a part uses only the Noetherian topology of the object space.
-/
noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active

section Topology
variable {X R : Type*} [TopologicalSpace X]

/-- A strict chain of irreducible closed sets persists on every open
neighbourhood of any point of its smaller member. -/
theorem exists_positive_neighbourhood_point (hpos : 0 < topologicalKrullDim X) :
    ∃ x : X, ∀ U : Set X, IsOpen U → x ∈ U → 0 < topologicalKrullDim U := by
  obtain ⟨A, B, hAB⟩ := Order.krullDim_pos_iff.mp hpos
  obtain ⟨x,hx⟩ := A.2.nonempty
  refine ⟨x, fun U ho hu ↦ ?_⟩
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : U → X)
    ho.isOpenEmbedding_subtypeVal
  apply Order.krullDim_pos_iff.mpr
  exact ⟨e.symm ⟨A, ⟨⟨x,hu⟩,hx⟩⟩, e.symm ⟨B, ⟨⟨x,hu⟩,hAB.le hx⟩⟩,
    e.symm.strictMono hAB⟩

/-- The smallest saturated clopen neighbourhood of a point. -/
theorem exists_least_saturated_clopen [NoetherianSpace X] (s t : R → X) (x : X) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ (∀ r, s r ∈ U ↔ t r ∈ U) ∧
      ∀ W : Set X, IsClopen W → (∀ r, s r ∈ W ↔ t r ∈ W) → x ∈ W → U ⊆ W := by
  let F : Set (Closeds X) := {C | IsOpen (C : Set X) ∧ x ∈ C ∧ (∀ r, s r ∈ C ↔ t r ∈ C)}
  have hn : F.Nonempty := ⟨⊤,isOpen_univ,mem_univ x,fun _ ↦ Iff.rfl⟩
  obtain ⟨C,⟨ho,hx,hs⟩,hmin⟩ := wellFounded_lt.has_min F hn
  refine ⟨C, ⟨C.isClosed,ho⟩, hx, hs, ?_⟩
  intro W hw hsw hxw
  let D : Closeds X := ⟨(C : Set X) ∩ W, C.isClosed.inter hw.isClosed⟩
  have hd : D ∈ F := ⟨ho.inter hw.isOpen, ⟨hx,hxw⟩, fun r ↦ and_congr (hs r) (hsw r)⟩
  have hle : D ≤ C := inter_subset_left
  have hcd : C ≤ D := by
    by_contra h
    exact hmin D hd (lt_of_le_not_ge hle h)
  exact fun _ h ↦ (hcd h).2

/-- The minimality test ranges over *all* nonempty saturated clopen subsets,
including those of dimension zero. No composability of arrows is required. -/
theorem exists_positive_saturated_clopen [NoetherianSpace X] (s t : R → X)
    (hpos : 0 < topologicalKrullDim X) :
    ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ (∀ r, s r ∈ U ↔ t r ∈ U) ∧
      0 < topologicalKrullDim U ∧
      ∀ W : Set X, IsClopen W → (∀ r, s r ∈ W ↔ t r ∈ W) → W ⊆ U → W.Nonempty → W = U := by
  obtain ⟨x,hx⟩ := exists_positive_neighbourhood_point hpos
  obtain ⟨U,hu,hxu,hs,hmin⟩ := exists_least_saturated_clopen s t x
  refine ⟨U,hu,⟨x,hxu⟩,hs,hx U hu.isOpen hxu,?_⟩
  intro W hw hsw hsub hn
  apply Subset.antisymm hsub
  apply hmin W hw hsw
  by_contra h
  obtain ⟨w,hw'⟩ := hn
  exact hmin Wᶜ hw.compl (fun r ↦ not_congr (hsw r)) h (hsub hw') hw'
end Topology

variable {S : Scheme.{0}} {A : Atlas S}

/-- A positive-dimensional part of the object scheme, minimal among all
nonempty saturated clopens. It defines both an open and a closed immersion. -/
theorem exists_positive_saturated_part (J : ComplexAtlas A) (hpos : 0 < topologicalKrullDim A.U) :
    ∃ U : A.U.Opens, IsClopen (U : Set A.U) ∧ (U : Set A.U).Nonempty ∧
      IsClosedImmersion U.ι ∧ (∀ r : A.R, A.s r ∈ U ↔ A.t r ∈ U) ∧
      A.s ⁻¹ᵁ U = A.t ⁻¹ᵁ U ∧ 0 < topologicalKrullDim U ∧
      ∀ W : Set A.U, IsClopen W → (∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) →
        W ⊆ (U : Set A.U) → W.Nonempty → W = (U : Set A.U) := by
  have : IsSFT J.obj.π := J.objFT
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
  have : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace J.obj.π
  have : AlgebraicGeometry.IsNoetherian A.U := by constructor
  obtain ⟨C,hc,hn,hs,hp,hm⟩ := exists_positive_saturated_clopen A.s A.t hpos
  let U : A.U.Opens := ⟨C,hc.isOpen⟩
  refine ⟨U,hc,hn,?_,hs,?_,hp,hm⟩
  · apply IsClosedImmersion.of_isPreimmersion
    rw [U.range_ι]
    exact hc.isClosed
  · ext r
    exact hs r

#print axioms exists_positive_saturated_part
end Positive.Active
end
