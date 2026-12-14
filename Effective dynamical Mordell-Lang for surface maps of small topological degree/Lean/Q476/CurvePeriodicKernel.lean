import Q476.CurveReturn

/-! The periodicity certificate is stated on the original curve.
Equality of ideal sheaves identifies the scheme-theoretic image of the
generic endpoint. Transport to the normalization is then automatic. -/

namespace Q476.CurvePeriodicKernel

open AlgebraicGeometry CategoryTheory

universe u

variable {A C S T X : Scheme.{u}}

/-- A morphism whose kernel cuts out the given closed subscheme factors
through it with dense image. -/
theorem dominant_endpoint (ι : A ⟶ X) [IsClosedImmersion ι]
    (f : T ⟶ X) [QuasiCompact f] (period : ι.ker = f.ker) :
    ∃ p : T ⟶ A, IsDominant p ∧ f = p ≫ ι := by
  let p := IsClosedImmersion.lift ι f period.le
  have factor : p ≫ ι = f := IsClosedImmersion.lift_fac ι f period.le
  have image : closure (Set.range f) = Set.range ι := by
    rw [← Scheme.Hom.support_ker, ← period, Scheme.Hom.support_ker,
      ι.isClosedEmbedding.isClosed_range.closure_eq]
  have included : closure (Set.range f) ⊆ ι '' closure (Set.range p) := by
    apply closure_minimal _ (ι.isClosedEmbedding.isClosedMap _ isClosed_closure)
    rintro _ ⟨t, rfl⟩
    exact ⟨p t, subset_closure (Set.mem_range_self t),
      (Scheme.Hom.comp_apply p ι t).symm.trans (congrArg (fun m : T ⟶ X => m t) factor)⟩
  rw [image] at included
  refine ⟨p, ⟨?_⟩, factor.symm⟩
  intro a
  obtain ⟨b, hb, e⟩ := included (Set.mem_range_self a)
  exact ι.isClosedEmbedding.injective e ▸ hb

variable [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral C]

theorem generic_dominant (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] :
    IsDominant (Y.fromSpecStalk (genericPoint Y)) := by
  refine ⟨fun y => ?_⟩
  have sub : {genericPoint Y} ⊆ Set.range (Y.fromSpecStalk (genericPoint Y)) :=
    Set.singleton_subset_iff.mpr
      ⟨IsLocalRing.closedPoint Y.functionField, Scheme.fromSpecStalk_closedPoint⟩
  apply closure_mono sub
  rw [show closure {genericPoint Y} = Set.univ from genericPoint_spec Y]
  exact Set.mem_univ y

set_option backward.isDefEq.respectTransparency false in
/-- The generic point of the normalization maps to the generic point of
the curve. Its map of spectra is dominant because both are spectra of fields. -/
theorem change_generic_point (ν : C ⟶ A) (σ : Spec A.functionField ⟶ C)
    (section_eq : σ ≫ ν = A.fromSpecStalk (genericPoint A)) :
    ∃ q : Spec C.functionField ⟶ Spec A.functionField, IsDominant q ∧
      q ≫ A.fromSpecStalk (genericPoint A) = C.fromSpecStalk (genericPoint C) ≫ ν := by
  have : IsDominant (σ ≫ ν) := by rw [section_eq]; exact generic_dominant A
  have : IsDominant ν := IsDominant.of_comp σ ν
  have := generic_dominant C
  obtain ⟨q, hq⟩ := CurveReturn.factor_generic (C.fromSpecStalk (genericPoint C) ≫ ν)
  let _ : Unique (Spec A.functionField) :=
    inferInstanceAs (Unique (Spec (.of (A.functionField : Type u))))
  refine ⟨q, ⟨Function.Surjective.denseRange ?_⟩, hq⟩
  intro z
  exact ⟨IsLocalRing.closedPoint C.functionField, Subsingleton.elim _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- A legal generic orbit on the original curve, with the same kernel at
the end as at the start, yields a dominant return on its normalization. -/
theorem periodic_block [S.IsSeparated] [IsLocallyNoetherian C]
    (sC : C ⟶ S) (sX : X ⟶ S) [IsProper sC] [IsProper sX]
    (dim : Order.krullDim C ≤ 1)
    (normal : ∀ z : C, IsIntegrallyClosed (C.presheaf.stalk z))
    (V : X.Opens) (step : V.toScheme ⟶ X) (ν : C ⟶ A) (ι : A ⟶ X)
    [IsClosedImmersion ι] (baseν : (ν ≫ ι) ≫ sX = sC)
    (σ : Spec A.functionField ⟶ C) [IsDominant σ]
    (section_eq : σ ≫ ν = A.fromSpecStalk (genericPoint A))
    (j : ℕ) (positive : 0 < j)
    (orbit : ℕ → (Spec A.functionField ⟶ X))
    (base : ∀ r, orbit r ≫ sX = A.fromSpecStalk (genericPoint A) ≫ ι ≫ sX)
    (start : orbit 0 = A.fromSpecStalk (genericPoint A) ≫ ι)
    (legalStep : ∀ r < j, ∃ k : Spec A.functionField ⟶ V.toScheme,
      k ≫ V.ι = orbit r ∧ k ≫ step = orbit (r + 1))
    [QuasiCompact (orbit j)] (period : ι.ker = (orbit j).ker) :
    ∃ block : CurveProjection.Block V step (ν ≫ ι) j,
      IsDominant block.u ∧ block.u ≫ sC = sC ∧ ∀ r, block.π r ≫ sX = sC := by
  obtain ⟨p, dominant, endpoint⟩ := dominant_endpoint ι (orbit j) period
  obtain ⟨q, hq, qη⟩ := change_generic_point ν σ section_eq
  have start' : q ≫ orbit 0 = C.fromSpecStalk (genericPoint C) ≫ (ν ≫ ι) := by
    rw [start, ← Category.assoc, qη, Category.assoc]
  have base' (r : ℕ) : (q ≫ orbit r) ≫ sX = C.fromSpecStalk (genericPoint C) ≫ sC := by
    rw [Category.assoc, base, ← Category.assoc, qη, Category.assoc,
      ← Category.assoc ν ι sX, baseν]
  have steps (r : ℕ) (hr : r < j) : ∃ k : Spec C.functionField ⟶ V.toScheme,
      k ≫ V.ι = q ≫ orbit r ∧ k ≫ step = q ≫ orbit (r + 1) := by
    obtain ⟨k, h₁, h₂⟩ := legalStep r hr
    exact ⟨q ≫ k, by rw [Category.assoc, h₁], by rw [Category.assoc, h₂]⟩
  have endpoint' : q ≫ orbit j = (q ≫ p) ≫ ι := by rw [endpoint, Category.assoc]
  obtain ⟨block, dominantReturn, baseReturn, projections⟩ :=
    CurveReturn.exists_dominant_block sC sX dim normal V step ν ι baseν σ section_eq j
      positive (fun r => q ≫ orbit r) base' start' steps (q ≫ p) endpoint'
  exact ⟨block, dominantReturn, baseReturn, fun r => (projections r).2⟩

end Q476.CurvePeriodicKernel
