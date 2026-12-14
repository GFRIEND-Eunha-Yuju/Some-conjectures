import Q473.CountBridge.GeneralType
import Q473.HeightBridge.TopForms

/-! Invariance of the pluricanonical growth condition under a change of model
by an isomorphism over the ground field. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k : Type} [Field k]

/-- Transport the top form by viewing the field isomorphism as localization
at the units. The basis determinant then transforms without a scale factor. -/
private theorem differential_det_equiv {F G : Type} [Field F] [Field G]
    [Algebra k F] [Algebra k G] (e : F ≃ₐ[k] G) {n : ℕ}
    (b : Basis (Fin (n + 1)) F Ω[F⁄k]) :
    ∃ B : Basis (Fin (n + 1)) G Ω[G⁄k], ∀ a : Fin (n + 1) → F,
      e (b.det (fun i => KaehlerDifferential.D k F (a i))) =
        B.det (fun i => KaehlerDifferential.D k G (e (a i))) := by
  let : Algebra F G := e.toRingEquiv.toRingHom.toAlgebra
  let : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  let : IsLocalization (IsUnit.submonoid F) G :=
    IsLocalization.of_le_isUnit_of_bijective Algebra.algebraMapSubmonoid_isUnit_le e.bijective
  let B := b.ofIsLocalizedModule G (IsUnit.submonoid F) (KaehlerDifferential.map k k F G)
  have hB : (fun i => KaehlerDifferential.map k k F G (b i)) = ⇑B := by
    funext i
    simp only [B, Basis.ofIsLocalizedModule_apply]
  have hμ : ∀ (r : F) (v : Ω[F⁄k]), KaehlerDifferential.map k k F G (r • v) =
      algebraMap F G r • KaehlerDifferential.map k k F G v := by
    intro r v
    rw [map_smul, algebraMap_smul]
  refine ⟨B, fun a => ?_⟩
  have h := tuple_transition_det (algebraMap F G)
    (KaehlerDifferential.map k k F G).toAddMonoidHom hμ B
    (fun i => KaehlerDifferential.D k F (a i)) b
  change B.det (fun i => KaehlerDifferential.map k k F G
    (KaehlerDifferential.D k F (a i))) =
    B.det (fun i => KaehlerDifferential.map k k F G (b i)) *
      algebraMap F G (b.det (fun i => KaehlerDifferential.D k F (a i))) at h
  rw [hB, B.det_self, one_mul] at h
  simp only [KaehlerDifferential.map_D] at h
  exact h.symm

variable {X Y : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
/-- The map on the generic stalk commutes both with the ground field and
with the map from each local ring. -/
private theorem generic_stalk_iso [IsIntegral X] [IsIntegral Y]
    (x : X ⟶ ptSpec k) (y : Y ⟶ ptSpec k) (f : Y ⟶ X) [IsIso f] (hf : f ≫ x = y)
    [Algebra k X.functionField]
    (hx : algebraMap k X.functionField =
      (SchemePoints.sectionScalar x ⊤ ≫ X.germToFunctionField ⊤).hom)
    [Algebra k Y.functionField]
    (hy : algebraMap k Y.functionField =
      (SchemePoints.sectionScalar y ⊤ ≫ Y.germToFunctionField ⊤).hom) :
    ∃ E : X.functionField ≃ₐ[k] Y.functionField, ∀ (p : Y) (a : X.presheaf.stalk (f p)),
      E (algebraMap (X.presheaf.stalk (f p)) X.functionField a) =
        algebraMap (Y.presheaf.stalk p) Y.functionField (f.stalkMap p a) := by
  let t := X.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f).symm)
  let φ : X.functionField ⟶ Y.functionField := t.hom ≫ f.stalkMap (genericPoint Y)
  have : IsIso φ := by unfold φ; infer_instance
  have htop : X.germToFunctionField ⊤ ≫ φ = f.appTop ≫ Y.germToFunctionField ⊤ := by
    unfold φ t Scheme.germToFunctionField TopCat.Presheaf.stalkCongr
    rw [X.presheaf.germ_stalkSpecializes_assoc, f.germ_stalkMap]
    rfl
  have hbase : SchemePoints.sectionScalar x ⊤ ≫ X.germToFunctionField ⊤ ≫ φ =
      SchemePoints.sectionScalar y ⊤ ≫ Y.germToFunctionField ⊤ := by
    rw [htop, ← hf]
    simp [SchemePoints.sectionScalar, Category.assoc]
  let ψ : X.functionField →ₐ[k] Y.functionField :=
    { φ.hom with
      commutes' := by
        intro a
        rw [hx, hy]
        exact congrArg (fun l : CommRingCat.of k ⟶ Y.functionField => l.hom a) hbase }
  refine ⟨AlgEquiv.ofBijective ψ (ConcreteCategory.bijective_of_isIso φ), ?_⟩
  intro p a
  have hs := (genericPoint_spec Y).specializes (show p ∈ Set.univ from trivial)
  have h : X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
      (show f p ∈ Set.univ from trivial)) ≫ φ =
      f.stalkMap p ≫ Y.presheaf.stalkSpecializes hs := by
    unfold φ t TopCat.Presheaf.stalkCongr
    rw [← Category.assoc, X.presheaf.stalkSpecializes_comp]
    exact f.stalkSpecializes_stalkMap _ _ hs
  exact congrArg (fun l : X.presheaf.stalk (f p) ⟶ Y.functionField => l.hom a) h

private theorem canonicalGrowth_iso [IsIntegral X] [IsIntegral Y]
    (x : X ⟶ ptSpec k) (y : Y ⟶ ptSpec k) (f : Y ⟶ X) [IsIso f] (hf : f ≫ x = y)
    (g : CanonicalGrowth x) : CanonicalGrowth y := by
  obtain ⟨A, hx, n, b, c, hc, H⟩ := g
  let : Algebra k X.functionField := A
  let : Algebra k Y.functionField :=
    (SchemePoints.sectionScalar y ⊤ ≫ Y.germToFunctionField ⊤).hom.toAlgebra
  obtain ⟨E, hE⟩ := generic_stalk_iso x y f hf hx rfl
  obtain ⟨B, hB⟩ := differential_det_equiv E b
  refine ⟨inferInstance, rfl, n, B, c, hc, ?_⟩
  intro N
  obtain ⟨m, hm, V, hV, hdim, hstalk⟩ := H N
  let : FiniteDimensional k V := hV
  refine ⟨m, hm, V.map E.toLinearEquiv.toLinearMap, ?_, ?_, ?_⟩
  · exact Module.Finite.equiv (E.toLinearEquiv.submoduleMap V)
  · rw [E.toLinearEquiv.finrank_map_eq]
    exact hdim
  · rintro _ ⟨v, hv, rfl⟩ p
    obtain ⟨a, s, hs⟩ := hstalk v hv (f p)
    refine ⟨f.stalkMap p a, fun i => f.stalkMap p (s i), ?_⟩
    change E v = _
    rw [hs, map_mul, map_pow, hB (fun i =>
      algebraMap (X.presheaf.stalk (f p)) X.functionField (s i))]
    simp only [hE]

/-- Smooth general type is invariant under isomorphisms over the base. -/
theorem smoothGeneralType_iso (x : X ⟶ ptSpec k) (y : Y ⟶ ptSpec k)
    (e : X ≅ Y) (he : e.hom ≫ y = x) (g : SmoothGeneralType x) : SmoothGeneralType y := by
  let : IsIntegral X := g.integral
  let : IsIntegral Y := IsIntegral.of_isIso e.hom
  have hf : e.inv ≫ x = y := by rw [← he, e.inv_hom_id_assoc]
  refine ⟨?_, ?_, ?_, canonicalGrowth_iso x y e.inv hf g.growth⟩
  · rw [← IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact g.positive
  · let := g.smooth
    rw [← hf]
    infer_instance
  · let := g.proper
    rw [← hf]
    infer_instance

end Q473.CountBridge
