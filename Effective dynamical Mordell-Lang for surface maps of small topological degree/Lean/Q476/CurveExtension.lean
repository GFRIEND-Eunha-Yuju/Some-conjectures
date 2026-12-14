import Mathlib

/-! Extension of rational maps from an integral curve to a proper target.

The generic morphism first extends over a valuation stalk by properness.
Spreading out this morphism gives an open representative of the original
rational map containing the point. The representatives then glue on the
maximal domain of definition. -/

namespace Q476.CurveExtension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

set_option backward.isDefEq.respectTransparency false in
/-- The generic restriction of a partial map can be computed via any stalk
in its domain. -/
theorem generic_restriction (p : X.PartialMap Y) {x : X} (hx : x ∈ p.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      p.fromSpecStalkOfMem hx = p.fromFunctionField := by
  have hη : genericPoint X ∈ p.domain :=
    (genericPoint_specializes x).mem_open p.domain.2 hx
  have eq : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      p.domain.fromSpecStalkOfMem x hx =
      p.domain.fromSpecStalkOfMem (genericPoint X) hη := by
    rw [← cancel_mono p.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  change _ ≫ p.domain.fromSpecStalkOfMem x hx ≫ p.hom =
    p.domain.fromSpecStalkOfMem (genericPoint X) hη ≫ p.hom
  rw [← Category.assoc, eq]

variable (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]

set_option backward.isDefEq.respectTransparency false in
/-- The properness criterion gives a morphism on the spectrum of the
local ring compatible with the generic point and with the base. -/
theorem lift_at_valuation_stalk (x : X) [ValuationRing (X.presheaf.stalk x)]
    (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ ψ : Spec (X.presheaf.stalk x) ⟶ Y,
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ ψ = φ ∧
      ψ ≫ sY = X.fromSpecStalk x ≫ sX := by
  have criterion : ValuativeCriterion sY := by
    have proper := ‹IsProper sY›
    rw [IsProper.eq_valuativeCriterion] at proper
    exact proper.1.1.1
  let square : ValuativeCommSq sY := {
    R := X.presheaf.stalk x
    K := X.functionField
    i₁ := φ
    i₂ := X.fromSpecStalk x ≫ sX
    commSq := ⟨by
      change φ ≫ sY = Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        X.fromSpecStalk x ≫ sX
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc, hφ]⟩ }
  obtain ⟨lift⟩ := criterion square
  exact ⟨lift.default.l, lift.default.fac_left, lift.default.fac_right⟩

set_option backward.isDefEq.respectTransparency false in
/-- The lift spreads to a neighborhood without changing the rational map. -/
theorem mem_domain_at_valuation_stalk (f : X ⤏ Y)
    (baseCompat : f.compHom sY = sX.toRationalMap)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : x ∈ f.domain := by
  have hφ : f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX :=
    ((Scheme.RationalMap.equivFunctionField sX sY).symm ⟨f, baseCompat⟩).property
  obtain ⟨ψ, generic, base⟩ := lift_at_valuation_stalk sX sY x f.fromFunctionField hφ
  let p := Scheme.PartialMap.ofFromSpecStalk sX sY ψ base
  have hx : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY ψ base
  have stalk : p.fromSpecStalkOfMem hx = ψ :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY ψ base
  refine Scheme.RationalMap.mem_domain.mpr ⟨p, hx, ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, ← generic_restriction p hx,
    stalk, generic]

/-- The dimension bound includes the generic point, where the stalk is
already a field. The local criterion covers that case too. -/
theorem valuation_stalk [IsLocallyNoetherian X] (dim : Order.krullDim X ≤ 1)
    (x : X) (normal : IsIntegrallyClosed (X.presheaf.stalk x)) :
    ValuationRing (X.presheaf.stalk x) := by
  have height : Order.coheight x ≤ 1 := by
    exact_mod_cast (Order.coheight_le_krullDim x).trans dim
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
    krullDimLE_of_coheight_le (n := 1) (by simpa using height)
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.presheaf.stalk x)).out 4 2).mp
  refine ⟨normal, ?_⟩
  intro P hP prime
  exact IsLocalRing.eq_maximalIdeal (prime.isMaximal_of_ne_bot hP)

/-- On an integral locally Noetherian normal scheme of dimension at most one,
every rational map over the base to a proper target is defined everywhere. -/
theorem domain_eq_top [IsLocallyNoetherian X] (dim : Order.krullDim X ≤ 1)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : X ⤏ Y) (baseCompat : f.compHom sY = sX.toRationalMap) :
    f.domain = ⊤ := by
  apply top_unique
  intro x _
  have := valuation_stalk dim x (normal x)
  exact mem_domain_at_valuation_stalk sX sY f baseCompat x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Separatedness gives equality on the entire source from equality as
rational maps. -/
theorem hom_ext [Y.IsSeparated] {F G : X ⟶ Y}
    (h : F.toRationalMap = G.toRationalMap) : F = G := by
  have eq : F.toPartialMap.hom = F.toPartialMap.domain.ι ≫ G :=
    (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
      (f := F.toPartialMap) (g := G) (terminal.from X) (terminal.from Y)
      (terminal.comp_from G)).mp
        (Scheme.PartialMap.toRationalMap_eq_iff.mp h)
  exact (cancel_epi X.topIso.hom).mp eq

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A partial map with full domain is induced by a scheme morphism. -/
theorem hom_of_full_domain (p : X.PartialMap Y) (h : p.domain = ⊤) :
    ∃ F : X ⟶ Y, F.toPartialMap = p := by
  obtain ⟨U, dense, g⟩ := p
  change U = ⊤ at h
  subst U
  refine ⟨X.topIso.inv ≫ g, ?_⟩
  refine Scheme.PartialMap.ext _ _ ?_ ?_
  · rfl
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Extension of rational maps from a normal integral curve to a proper
scheme over a separated base, including uniqueness over the base. -/
theorem exists_unique_extension [S.IsSeparated] [IsLocallyNoetherian X]
    (dim : Order.krullDim X ≤ 1)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : X ⤏ Y) (baseCompat : f.compHom sY = sX.toRationalMap) :
    ∃! F : X ⟶ Y, F.toRationalMap = f ∧ F ≫ sY = sX := by
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from sY]
    infer_instance
  have full : f.toPartialMap.domain = ⊤ := domain_eq_top sX sY dim normal f baseCompat
  obtain ⟨F, hF⟩ := hom_of_full_domain f.toPartialMap full
  have represents : F.toRationalMap = f := by
    change F.toPartialMap.toRationalMap = f
    rw [hF, Scheme.RationalMap.toRationalMap_toPartialMap]
  refine ⟨F, ⟨represents, ?_⟩, ?_⟩
  · apply hom_ext
    change F.toRationalMap.compHom sY = sX.toRationalMap
    rw [represents, baseCompat]
  · intro G hG
    exact hom_ext (hG.1.trans represents.symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In terms of a given morphism on a dense open subset, the extension
agrees on the whole specified open subset. -/
theorem extend_partial_map [S.IsSeparated] [IsLocallyNoetherian X]
    (dim : Order.krullDim X ≤ 1)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (p : X.PartialMap Y) (base : p.hom ≫ sY = p.domain.ι ≫ sX) :
    ∃! F : X ⟶ Y, p.hom = p.domain.ι ≫ F ∧ F ≫ sY = sX := by
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from sY]
    infer_instance
  have baseCompat : p.toRationalMap.compHom sY = sX.toRationalMap := by
    change (p.compHom sY).toRationalMap = sX.toPartialMap.toRationalMap
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
      (f := p.compHom sY) (g := sX) (terminal.from X) (terminal.from S)
      (terminal.comp_from sX)).mpr base
  have agrees (F : X ⟶ Y) : F.toRationalMap = p.toRationalMap ↔ p.hom = p.domain.ι ≫ F := by
    rw [eq_comm]
    exact Scheme.PartialMap.toRationalMap_eq_iff.trans
      (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
        (f := p) (g := F) (terminal.from X) (terminal.from Y) (terminal.comp_from F))
  obtain ⟨F, hF, unique⟩ :=
    exists_unique_extension sX sY dim normal p.toRationalMap baseCompat
  exact ⟨F, ⟨(agrees F).mp hF.1, hF.2⟩,
    fun G hG => unique G ⟨(agrees G).mpr hG.1, hG.2⟩⟩

end Q476.CurveExtension
