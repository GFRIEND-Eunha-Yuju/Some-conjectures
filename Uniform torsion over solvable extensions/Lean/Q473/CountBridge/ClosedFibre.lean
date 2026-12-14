import Q473.CountBridge.ProperFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Height TopologicalSpace

namespace Q473.CountBridge

universe u

/-- Base change of a closed immersion along a reduced point is an isomorphism
    whenever the point belongs to its image. -/
theorem lift_through_closed {X Z T : Scheme.{u}} [IsReduced T]
    (i : Z ⟶ X) [IsClosedImmersion i] (a : T ⟶ X) (ha : Set.range a ⊆ Set.range i) :
    ∃ z : T ⟶ Z, z ≫ i = a := by
  have : AlgebraicGeometry.Surjective (pullback.fst a i) := by
    rw [AlgebraicGeometry.surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun t => ha ⟨t, rfl⟩
  have : IsIso (pullback.fst a i) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.fst a i) ≫ pullback.snd a i, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

/-- The closed locus alone needs to have finite topological fibres over the
    selected parameters. The ambient proper family may have larger fibres. -/
theorem Problem.bounded_of_closed_finite_fibres {k : Type u} [Field k]
    (P : Problem k) [NoetherianSpace P.B] [IsProper P.x] (hZ : IsClosed P.locus)
    (h : ∀ t ∈ P.parameters, (P.locus ∩ P.x ⁻¹' {t}).Finite) : P.Bounded := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := P.X) ⟨P.locus, hZ⟩
  have hr : Set.range I.subschemeι = P.locus := by
    rw [I.range_subschemeι]
    rfl
  have hf (t : P.B) (ht : t ∈ P.parameters) :
      ((I.subschemeι ≫ P.x) ⁻¹' {t}).Finite := by
    apply Set.Finite.of_finite_image (f := I.subschemeι) _
      I.subschemeι.isClosedEmbedding.injective.injOn
    apply (h t ht).subset
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hr ▸ Set.mem_range_self p, hp⟩
  obtain ⟨d, hd⟩ := proper_finite_fibre_bound (I.subschemeι ≫ P.x)
  refine ⟨d, ?_⟩
  intro b
  choose lift hl using fun a : P.points b =>
    lift_through_closed I.subschemeι a.val.val (by rw [hr]; exact a.property)
  apply (hd k b.val (fun t => hf _ (b.property.2 ⟨t, rfl⟩))).of_injective
    (fun a => ⟨lift a, by rw [← Category.assoc, hl]; exact a.val.property⟩)
  intro a a' h
  have he : lift a = lift a' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext ((hl a).symm.trans
    ((congrArg (fun z => z ≫ I.subschemeι) he).trans (hl a'))))

/-- In a zero-dimensional Noetherian T₀ space every point closure is an
    irreducible component, and different points give different components. -/
theorem finite_of_topologicalKrullDim_nonpos {X : Type*} [TopologicalSpace X]
    [T0Space X] [NoetherianSpace X] (h : topologicalKrullDim X ≤ 0) : Finite X := by
  have he (x : X) : closure ({x} : Set X) = irreducibleComponent x := by
    let A : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let B : IrreducibleCloseds X :=
      ⟨irreducibleComponent x, isIrreducible_irreducibleComponent, isClosed_irreducibleComponent⟩
    have hab : A ≤ B := closure_minimal
      (Set.singleton_subset_iff.mpr mem_irreducibleComponent) isClosed_irreducibleComponent
    have hmax : IsMax A := Order.krullDim_nonpos_iff_forall_isMax.mp h A
    exact congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) (le_antisymm hab (hmax hab))
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  apply Finite.of_injective (fun x : X =>
    (⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩ :
      irreducibleComponents X))
  intro x y hxy
  have eq : irreducibleComponent x = irreducibleComponent y := congrArg Subtype.val hxy
  have xy : Specializes x y := specializes_iff_mem_closure.mpr (by
    rw [he, eq]; exact mem_irreducibleComponent)
  have yx : Specializes y x := specializes_iff_mem_closure.mpr (by
    rw [he, ← eq]; exact mem_irreducibleComponent)
  exact (xy.antisymm yx).eq

/-- The zero-dimensional case of the closed-locus fibre problem. -/
theorem Problem.bounded_of_closed_dimension_zero {k : Type u} [Field k]
    (P : Problem k) [NoetherianSpace P.B] [NoetherianSpace P.X] [IsProper P.x]
    (hZ : IsClosed P.locus) (h : P.FiberDimensionLE 0) : P.Bounded := by
  apply P.bounded_of_closed_finite_fibres hZ
  intro t ht
  have dim := h t ht
  rw [Nat.cast_zero] at dim
  let fiber := {y : {z : P.X // P.x z = t} // y.val ∈ P.locus}
  have : NoetherianSpace {z : P.X // P.x z = t} :=
    NoetherianSpace.set {z : P.X | P.x z = t}
  have : NoetherianSpace fiber :=
    NoetherianSpace.set {y : {z : P.X // P.x z = t} | y.val ∈ P.locus}
  have : Finite fiber := finite_of_topologicalKrullDim_nonpos dim
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun a : ↥(P.locus ∩ P.x ⁻¹' {t}) =>
    (⟨⟨a.val, a.property.2⟩, a.property.1⟩ : fiber))
  intro a a' h
  exact Subtype.ext (congrArg (fun z : fiber => z.val.val) h)

end Q473.CountBridge
