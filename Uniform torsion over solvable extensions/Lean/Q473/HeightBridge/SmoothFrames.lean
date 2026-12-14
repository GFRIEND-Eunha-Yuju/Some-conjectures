import Q473.HeightBridge.SmoothDlog
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Logarithmic frames on a smooth integral scheme over a number field

A standard smooth affine chart supplies a basis consisting of differentials
of regular functions. Localizing once at the generic point identifies the
index cardinality. Localizing at each stalk of the chart keeps the same
regular functions and the same ordering.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Q473.Height

namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- A standard smooth presentation gives a coordinate basis. Comparison
over the fraction field puts the basis in the prescribed indexing set. -/
theorem coordinates_of_standardSmooth [Algebra.IsStandardSmooth k R]
    (F : Type) [Field F] [Algebra k F] [Algebra R F] [IsFractionRing R F]
    [IsScalarTower k R F] {n : ℕ} (b : Basis (Fin (n + 1)) F Ω[F⁄k]) :
    ∃ (a : Fin (n + 1) → R) (B : Basis (Fin (n + 1)) R Ω[R⁄k]),
      ∀ i, B i = KaehlerDifferential.D k R (a i) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := R)
  let _ := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  let generic := P.basisKaehler.ofIsLocalizedModule F (nonZeroDivisors R)
    (KaehlerDifferential.map k k R F)
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis generic).symm.trans
    (finrank_eq_card_basis b))
  refine ⟨fun i => P.val (e.symm i), P.basisKaehler.reindex e, ?_⟩
  intro i
  rw [Basis.reindex_apply, P.basisKaehler_apply]

/-- Relative coordinate derivatives remain a basis after any localization. -/
theorem localized_coordinate_basis (S : Type) [CommRing S] [Algebra R S] [Algebra k S]
    [IsScalarTower k R S] (M : Submonoid R) [IsLocalization M S]
    {J : Type} (a : J → R) (B : Basis J R Ω[R⁄k])
    (hB : ∀ i, B i = KaehlerDifferential.D k R (a i)) :
    ∃ C : Basis J S Ω[S⁄k], ∀ i,
      C i = KaehlerDifferential.D k S (algebraMap R S (a i)) := by
  refine ⟨B.ofIsLocalizedModule S M (KaehlerDifferential.map k k R S), fun i => ?_⟩
  rw [Basis.ofIsLocalizedModule_apply, hB, KaehlerDifferential.map_D]

end Algebra

variable {k : Type} [Field k] {X : Scheme.{0}} (z : X ⟶ Spec (CommRingCat.of k))

set_option backward.isDefEq.respectTransparency false in
/-- Over the spectrum of a field the nonempty base open is the whole
base. Its coordinate ring is identified with the given ground field. -/
theorem standardSmooth_chart [Smooth z] (p : X) :
    ∃ V : X.Opens, p ∈ V ∧ IsAffineOpen V ∧
      letI := ChartDomain.chartAlgebra z V
      Algebra.IsStandardSmooth k Γ(X,V) := by
  obtain ⟨U, _, V, hV, hp, e, hs⟩ := Smooth.exists_isStandardSmooth z p
  let _ : Subsingleton (Spec (CommRingCat.of k)) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (z p)]
    exact e hp
  subst U
  let iso := Scheme.ΓSpecIso (CommRingCat.of k)
  let equiv : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    RingEquiv.ofBijective iso.inv.hom (ConcreteCategory.bijective_of_isIso iso.inv)
  have hequiv := (RingHom.IsStandardSmoothOfRelativeDimension.equiv equiv).isStandardSmooth
  exact ⟨V, hp, hV, hs.comp hequiv⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of scalars to the stalk agrees with first restricting them
to the chart and then taking their germ. -/
theorem chart_stalk_tower (U : X.Opens) (x : X) (hx : x ∈ U) :
    letI := ChartDomain.chartAlgebra z U
    letI := stalkBaseAlgebra z x
    letI := (X.presheaf.germ U x hx).hom.toAlgebra
    IsScalarTower k Γ(X,U) (X.presheaf.stalk x) := by
  letI := ChartDomain.chartAlgebra z U
  letI := stalkBaseAlgebra z x
  letI := (X.presheaf.germ U x hx).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change (SchemePoints.sectionScalar z ⊤ ≫ X.presheaf.germ ⊤ x trivial).hom =
    (SchemePoints.sectionScalar z U ≫ X.presheaf.germ U x hx).hom
  rw [SchemePoints.sectionScalar, SchemePoints.sectionScalar,
    Category.assoc, Category.assoc, X.presheaf.germ_res,
    Category.assoc, Category.assoc, X.presheaf.germ_res]

variable [IsIntegral X] [Smooth z] [Algebra k X.functionField] {n : ℕ}

set_option maxHeartbeats 700000 in
theorem etaleCoordinateDifferentials_of_smooth
    (scalar : algebraMap k X.functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom)
    (b : Basis (Fin (n + 1)) X.functionField Ω[X.functionField⁄k]) :
    EtaleCoordinateDifferentials z n := by
  intro p
  obtain ⟨U, hp, hU, hs⟩ := standardSmooth_chart z p
  let _ : Nonempty U := ⟨⟨p, hp⟩⟩
  let _ := ChartDomain.chartAlgebra z U
  let _ : Algebra.IsStandardSmooth k Γ(X,U) := hs
  let _ := ChartDomain.fractionRing X U hU
  let _ : IsScalarTower k Γ(X,U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap k X.functionField = (SchemePoints.sectionScalar z U ≫ X.germToFunctionField U).hom
    rw [scalar, ChartDomain.sectionScalar_germ, ChartDomain.sectionScalar_germ]
  obtain ⟨a, B, hB⟩ := coordinates_of_standardSmooth (R := Γ(X,U)) X.functionField b
  refine ⟨U, hp, a, ?_⟩
  intro x hx
  let _ := stalkBaseAlgebra z x
  let _ := (X.presheaf.germ U x hx).hom.toAlgebra
  let _ : IsScalarTower k Γ(X,U) (X.presheaf.stalk x) := chart_stalk_tower z U x hx
  let _ := hU.isLocalization_stalk ⟨x, hx⟩
  exact localized_coordinate_basis (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a B hB

/-- Smoothness and a basis of the generic relative differentials supply
a logarithmic coordinate frame around every point of the scheme. -/
theorem stalkDlog_of_smooth [NumberField k]
    (scalar : algebraMap k X.functionField =
      (SchemePoints.sectionScalar z ⊤ ≫ X.germToFunctionField ⊤).hom)
    (b : Basis (Fin (n + 1)) X.functionField Ω[X.functionField⁄k]) :
    ∀ p : X, ∃ U : X.Opens, p ∈ U ∧ ∃ f : Fin (n + 1) → X.functionField,
      ∀ x ∈ U, StalkDlogAt X x f :=
  stalkDlog_of_etale_coordinates z n (etaleCoordinateDifferentials_of_smooth z scalar b)

end Q473.CountBridge
