import Q476.CurveProjection

/-! Lifting the generic return to the normalization.
The only property of the normalization needed to construct the lift is
its canonical factorization of the generic point of the original curve. -/

namespace Q476.CurveReturn

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

variable {A C S X : Scheme.{u}}

/-- A point over a local ring factors through the stalk at its closed image. -/
theorem factor_at {R : CommRingCat.{u}} [IsLocalRing R] (p : Spec R ⟶ A)
    (x : A) (hx : p (closedPoint R) = x) :
    ∃ q : Spec R ⟶ Spec (A.presheaf.stalk x), q ≫ A.fromSpecStalk x = p := by
  subst x
  exact ⟨Spec.map (Scheme.stalkClosedPointTo p), Scheme.Spec_stalkClosedPointTo_fromSpecStalk p⟩

theorem dominant_generic {Z : Scheme.{u}} [IrreducibleSpace Z] [IrreducibleSpace A]
    (p : Z ⟶ A) [IsDominant p] : p (genericPoint Z) = genericPoint A := by
  have h : IsGenericPoint (p (genericPoint Z)) Set.univ := by
    simpa only [Set.image_univ, p.denseRange.closure_range] using
      (genericPoint_spec Z).image p.continuous
  exact h.eq (genericPoint_spec A)

variable [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral C]

set_option backward.isDefEq.respectTransparency false in
/-- The return at the generic point determines a map of function-field spectra. -/
theorem factor_generic (p : Spec C.functionField ⟶ A) [IsDominant p] :
    ∃ q : Spec C.functionField ⟶ Spec A.functionField,
      q ≫ A.fromSpecStalk (genericPoint A) = p := by
  let _ : Unique (Spec C.functionField) :=
    inferInstanceAs (Unique (Spec (.of (C.functionField : Type u))))
  apply factor_at p (genericPoint A)
  rw [Subsingleton.elim (closedPoint C.functionField) (genericPoint (Spec C.functionField))]
  exact dominant_generic p

set_option backward.isDefEq.respectTransparency false in
/-- Lift without choosing an inverse on any exceptional fiber. -/
theorem lift_generic (ν : C ⟶ A) (σ : Spec A.functionField ⟶ C)
    [IsDominant σ] (section_eq : σ ≫ ν = A.fromSpecStalk (genericPoint A))
    (p : Spec C.functionField ⟶ A) [IsDominant p] :
    ∃ back : Spec C.functionField ⟶ C, back ≫ ν = p ∧ IsDominant back := by
  obtain ⟨q, hq⟩ := factor_generic p
  let _ : Unique (Spec A.functionField) :=
    inferInstanceAs (Unique (Spec (.of (A.functionField : Type u))))
  have : IsDominant q := by
    refine ⟨Function.Surjective.denseRange ?_⟩
    intro z
    exact ⟨closedPoint C.functionField, Subsingleton.elim _ _⟩
  exact ⟨q ≫ σ, by rw [Category.assoc, section_eq, hq], inferInstance⟩

/-- The canonical maps in Mathlib's relative normalization supply the
factorization used in `lift_generic`. -/
theorem normalization_section
    [QuasiCompact (A.fromSpecStalk (genericPoint A))]
    [QuasiSeparated (A.fromSpecStalk (genericPoint A))] :
    (A.fromSpecStalk (genericPoint A)).toNormalization ≫
      (A.fromSpecStalk (genericPoint A)).fromNormalization =
        A.fromSpecStalk (genericPoint A) :=
  Scheme.Hom.toNormalization_fromNormalization _

set_option backward.isDefEq.respectTransparency false in
/-- The generic endpoint on the periodic curve, together with the canonical
generic section, suffices for a block with dominant return morphism. -/
theorem exists_dominant_block [S.IsSeparated] [IsLocallyNoetherian C]
    (sC : C ⟶ S) (sX : X ⟶ S) [IsProper sC] [IsProper sX]
    (dim : Order.krullDim C ≤ 1)
    (normal : ∀ z : C, IsIntegrallyClosed (C.presheaf.stalk z))
    (V : X.Opens) (step : V.toScheme ⟶ X) (ν : C ⟶ A) (ι : A ⟶ X)
    (baseν : (ν ≫ ι) ≫ sX = sC)
    (σ : Spec A.functionField ⟶ C) [IsDominant σ]
    (section_eq : σ ≫ ν = A.fromSpecStalk (genericPoint A))
    (j : ℕ) (positive : 0 < j)
    (orbit : ℕ → (Spec C.functionField ⟶ X))
    (base : ∀ r, orbit r ≫ sX = C.fromSpecStalk (genericPoint C) ≫ sC)
    (start : orbit 0 = C.fromSpecStalk (genericPoint C) ≫ (ν ≫ ι))
    (legalStep : ∀ r < j, ∃ k : Spec C.functionField ⟶ V.toScheme,
      k ≫ V.ι = orbit r ∧ k ≫ step = orbit (r + 1))
    (p : Spec C.functionField ⟶ A) [IsDominant p] (endpoint : orbit j = p ≫ ι) :
    ∃ block : CurveProjection.Block V step (ν ≫ ι) j, IsDominant block.u ∧
      block.u ≫ sC = sC ∧ ∀ r,
      C.fromSpecStalk (genericPoint C) ≫ block.π r = orbit r ∧ block.π r ≫ sX = sC := by
  obtain ⟨back, hback, dominant⟩ := lift_generic ν σ section_eq p
  have returns : orbit j = back ≫ (ν ≫ ι) := by
    rw [← Category.assoc, hback, endpoint]
  have baseBack : back ≫ sC = C.fromSpecStalk (genericPoint C) ≫ sC := by
    have h := base j
    rw [returns, Category.assoc, baseν] at h
    exact h
  obtain ⟨block, generic_eq, hb, hp⟩ :=
    CurveProjection.exists_block sC sX dim normal V step (ν ≫ ι) j positive
      orbit base start legalStep back baseBack returns
  have : IsDominant (C.fromSpecStalk (genericPoint C) ≫ block.u) := by
    rw [generic_eq]
    exact dominant
  exact ⟨block, IsDominant.of_comp (C.fromSpecStalk (genericPoint C)) block.u, hb, hp⟩

end Q476.CurveReturn
