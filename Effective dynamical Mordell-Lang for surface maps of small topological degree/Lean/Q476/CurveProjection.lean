import Q476.CurveExtension
import Q476.CurveLift

/-! Realizing a periodic orbit of the generic point on the normalization.
The step on the surface is a morphism on the legal open subset.
Agreement on that open subset is proved before taking points. -/

namespace Q476.CurveProjection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {C X S T : Scheme.{u}} [AlgebraicGeometry.IsIntegral C]

set_option backward.isDefEq.respectTransparency false in
theorem restrict_generic (a : C ⟶ X) :
    a.toRationalMap.fromFunctionField = C.fromSpecStalk (genericPoint C) ≫ a :=
  Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap a (genericPoint C)

theorem eq_of_generic [X.IsSeparated] (a b : C ⟶ X)
    (eq : C.fromSpecStalk (genericPoint C) ≫ a = C.fromSpecStalk (genericPoint C) ≫ b) :
    a = b := by
  apply CurveExtension.hom_ext
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [restrict_generic, restrict_generic, eq]

set_option backward.isDefEq.respectTransparency false in
/-- If the step holds at the generic point, both composites agree on the
entire inverse image of the open set where the surface step is legal. -/
theorem agree_on_legal_open [X.IsSeparated] (V : X.Opens) (step : V.toScheme ⟶ X)
    (a b : C ⟶ X) (k : Spec C.functionField ⟶ V.toScheme)
    (input : k ≫ V.ι = C.fromSpecStalk (genericPoint C) ≫ a)
    (output : k ≫ step = C.fromSpecStalk (genericPoint C) ≫ b) :
    (a ∣_ V) ≫ step = (a ⁻¹ᵁ V).ι ≫ b := by
  have hη : genericPoint C ∈ a ⁻¹ᵁ V := by
    let z := (isPullback_morphismRestrict a V).lift k
      (C.fromSpecStalk (genericPoint C)) input
    exact (genericPoint_specializes _).mem_open (a ⁻¹ᵁ V).2
      (z (IsLocalRing.closedPoint C.functionField)).2
  have lift_eq : (a ⁻¹ᵁ V).fromSpecStalkOfMem (genericPoint C) hη ≫ (a ∣_ V) = k := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc, input]
  let p : C.PartialMap X :=
    ⟨a ⁻¹ᵁ V, (a ⁻¹ᵁ V).2.dense ⟨_, hη⟩, (a ∣_ V) ≫ step⟩
  have same : p.toRationalMap = b.toRationalMap := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [restrict_generic b]
    change (a ⁻¹ᵁ V).fromSpecStalkOfMem (genericPoint C) hη ≫ (a ∣_ V) ≫ step = _
    rw [← Category.assoc, lift_eq, output]
  exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
    (f := p) (g := b) (terminal.from C) (terminal.from X) (terminal.comp_from b)).mp
      (Scheme.PartialMap.toRationalMap_eq_iff.mp same)

omit [AlgebraicGeometry.IsIntegral C] in
/-- Taking points of the pullback square works over any test scheme. -/
theorem agree_on_points (V : X.Opens) (step : V.toScheme ⟶ X) (a b : C ⟶ X)
    (agrees : (a ∣_ V) ≫ step = (a ⁻¹ᵁ V).ι ≫ b)
    (z : T ⟶ C) (w : T ⟶ V.toScheme) (input : w ≫ V.ι = z ≫ a) :
    w ≫ step = z ≫ b := by
  have h := congrArg (fun m : (a ⁻¹ᵁ V).toScheme ⟶ X =>
    (isPullback_morphismRestrict a V).lift w z input ≫ m) agrees
  simpa only [← Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd] using h

/-- A block of extended morphisms on the normalization. -/
structure Block (V : X.Opens) (step : V.toScheme ⟶ X) (ν : C ⟶ X) (j : ℕ) where
  positive : 0 < j
  u : C ⟶ C
  π : ℕ → (C ⟶ X)
  start : π 0 = ν
  returns : π j = u ≫ ν
  agrees : ∀ r < j, (π r ∣_ V) ≫ step = (π r ⁻¹ᵁ V).ι ≫ π (r + 1)

omit [AlgebraicGeometry.IsIntegral C] in
/-- Any implementation of the partial map correct on successful evaluations
gives the projection data on T-valued points. -/
theorem Block.projection {V : X.Opens} {step : V.toScheme ⟶ X} {ν : C ⟶ X} {j : ℕ}
    (block : Block V step ν j) (g : (T ⟶ X) → Option (T ⟶ X))
    (legal : ∀ z p, g z = some p → ∃ w : T ⟶ V.toScheme, w ≫ V.ι = z ∧ w ≫ step = p) :
    CurveLift.ProjectionData g (fun z : T ⟶ C => z ≫ block.u)
      (fun r z => z ≫ block.π r) j := by
  refine ⟨block.positive, ?_, ?_⟩
  · intro z
    change z ≫ block.π j = (z ≫ block.u) ≫ block.π 0
    rw [block.returns, block.start, Category.assoc]
  · intro r hr z p hp
    obtain ⟨w, hw, out⟩ := legal _ _ hp
    exact out.symm.trans (agree_on_points V step _ _ (block.agrees r hr) z w hw)

omit [AlgebraicGeometry.IsIntegral C] in
/-- The same block on the underlying scheme points. -/
theorem Block.schemeProjection {V : X.Opens} {step : V.toScheme ⟶ X} {ν : C ⟶ X} {j : ℕ}
    (block : Block V step ν j) (g : X → Option X)
    (legal : ∀ z p, g z = some p → ∃ h : z ∈ V, step ⟨z, h⟩ = p) :
    CurveLift.ProjectionData g (fun z : C => block.u z)
      (fun r z => block.π r z) j := by
  refine ⟨block.positive, ?_, ?_⟩
  · intro z
    change block.π j z = block.π 0 (block.u z)
    rw [block.returns, block.start, Scheme.Hom.comp_apply]
  · intro r hr z p hp
    obtain ⟨h, out⟩ := legal _ _ hp
    let w : (block.π r ⁻¹ᵁ V).toScheme := ⟨z, h⟩
    have lift_eq : (block.π r ∣_ V) w = ⟨block.π r z, h⟩ :=
      Subtype.ext (morphismRestrict_base_coe (block.π r) V w)
    have agree := congrArg (fun m : (block.π r ⁻¹ᵁ V).toScheme ⟶ X => m w)
      (block.agrees r hr)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, lift_eq] at agree
    exact out.symm.trans agree

variable (sC : C ⟶ S) (sX : X ⟶ S) [S.IsSeparated] [IsLocallyNoetherian C]
  [IsProper sX] (dim : Order.krullDim C ≤ 1)
  (normal : ∀ z : C, IsIntegrallyClosed (C.presheaf.stalk z))

include dim normal in
set_option backward.isDefEq.respectTransparency false in
/-- Extend a generic point over the ground scheme. -/
theorem extend_generic (p : Spec C.functionField ⟶ X)
    (base : p ≫ sX = C.fromSpecStalk (genericPoint C) ≫ sC) :
    ∃ a : C ⟶ X, C.fromSpecStalk (genericPoint C) ≫ a = p ∧ a ≫ sX = sC := by
  let e := Scheme.RationalMap.equivFunctionField sC sX
  obtain ⟨a, ⟨ha, hbase⟩, _⟩ := CurveExtension.exists_unique_extension sC sX dim normal
    (e ⟨p, base⟩).val (e ⟨p, base⟩).property
  refine ⟨a, ?_, hbase⟩
  rw [← restrict_generic, ha]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨p, base⟩)

include dim normal in
/-- A legal generic orbit whose endpoint lifts back to the normalization
determines an extended block. Only the first j steps need be legal.
The generic lifts can be chosen arbitrarily outside those indices. -/
theorem exists_block [IsProper sC] (V : X.Opens) (step : V.toScheme ⟶ X)
    (ν : C ⟶ X) (j : ℕ) (positive : 0 < j)
    (orbit : ℕ → (Spec C.functionField ⟶ X))
    (base : ∀ r, orbit r ≫ sX = C.fromSpecStalk (genericPoint C) ≫ sC)
    (start : orbit 0 = C.fromSpecStalk (genericPoint C) ≫ ν)
    (legalStep : ∀ r < j, ∃ k : Spec C.functionField ⟶ V.toScheme,
      k ≫ V.ι = orbit r ∧ k ≫ step = orbit (r + 1))
    (back : Spec C.functionField ⟶ C)
    (baseBack : back ≫ sC = C.fromSpecStalk (genericPoint C) ≫ sC)
    (returns : orbit j = back ≫ ν) :
    ∃ block : Block V step ν j,
      C.fromSpecStalk (genericPoint C) ≫ block.u = back ∧ block.u ≫ sC = sC ∧
      ∀ r, C.fromSpecStalk (genericPoint C) ≫ block.π r = orbit r ∧ block.π r ≫ sX = sC := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from sX]
    infer_instance
  obtain ⟨u, uη, ubase⟩ := extend_generic sC sC dim normal back baseBack
  choose π hπ hbase using fun r => extend_generic sC sX dim normal (orbit r) (base r)
  have initial : π 0 = ν := eq_of_generic _ _ ((hπ 0).trans start)
  have endMap : π j = u ≫ ν := by
    apply eq_of_generic
    rw [hπ j, returns, ← Category.assoc, uη]
  have agrees : ∀ r < j, (π r ∣_ V) ≫ step = (π r ⁻¹ᵁ V).ι ≫ π (r + 1) := by
    intro r hr
    obtain ⟨k, hin, hout⟩ := legalStep r hr
    exact agree_on_legal_open V step _ _ k (hin.trans (hπ r).symm)
      (hout.trans (hπ (r + 1)).symm)
  exact ⟨⟨positive, u, π, initial, endMap, agrees⟩, uη, ubase, fun r => ⟨hπ r, hbase r⟩⟩

end Q476.CurveProjection
