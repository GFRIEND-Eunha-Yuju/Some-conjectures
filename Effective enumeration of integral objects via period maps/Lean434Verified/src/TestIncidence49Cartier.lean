import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-!
# The base ideal on the domain of an extended projective map

The coordinates generate the unit ideal only on the smaller open. On the larger
open it is the incidence equations, not the unit-ideal condition, that extend.
The common factor can vanish there and gives an effective Cartier divisor.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace Positive.TheoremSix.Incidence49

variable {X Y T V : Scheme.{0}} {σ : Type}

/-- A schematically dense test suffices, even for sections of a nontrivial line.
The ideal of the sections on `T` need not be the unit ideal. -/
theorem incidence_cartier_of_ker (w : V ⟶ T) (hw : w.ker = ⊥) (f : T ⟶ PSpace σ)
    {L : T.Line} {s : σ → T.Raw} (hs : ∀ k, L.Reg (s k)) {I : T.IdealSheafData}
    (hI : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (w ≫ f) (fun k ↦ w.rawMap (s k))) :
    PSpace.Incidence f s ∧ I.IsCartier := by
  have inc := PSpace.Incidence.of_ker w hw hs hc.incidence
  refine ⟨inc, inc.isCartier hs hI w hw ?_⟩
  have ht : I.comap w = ⊤ := by
    refine ext_stalk fun x ↦ ?_
    rw [stalk_comap_span hI, stalk_top]
    obtain ⟨k, hk⟩ := hc.exists_isUnit x
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk
  rw [ht]
  exact isCartier_top

variable {W U : X.Opens}

/-- On a reduced base, density of `W` suffices for schematic density in `U`. -/
theorem ker_homOfLE_of_dense [AlgebraicGeometry.IsReduced X] (h : W ≤ U)
    (hd : Dense (W : Set X)) : (X.homOfLE h).ker = ⊥ := by
  have : IsDominant (X.homOfLE h) := by
    constructor
    have hpre : Dense (U.ι ⁻¹' (W : Set X)) := hd.preimage U.ι.isOpenMap
    refine hpre.mono ?_
    intro x hx
    exact ⟨⟨U.ι x, hx⟩, U.ι.isOpenEmbedding.injective (Scheme.homOfLE_apply h ⟨U.ι x, hx⟩)⟩
  have := isReduced_of_isOpenImmersion U.ι
  have := IsSchemeTheoreticallyDominant.of_isDominant (X.homOfLE h)
  exact IsSchemeTheoreticallyDominant.ker_eq_bot _

/-- The larger domain need not be smooth. The coordinates are required to be
base-point free only on `W`; the map `f` is given on all of `U`. -/
theorem incidence_cartier_of_dense [AlgebraicGeometry.IsReduced X] (h : W ≤ U)
    (hd : Dense (W : Set X)) (f : U.toScheme ⟶ PSpace σ) (s : σ → X.Raw)
    (hs : ∀ k x, X.RegAt x (s k)) (I : X.IdealSheafData)
    (hI : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (X.homOfLE h ≫ f) (fun k ↦ W.ι.rawMap (s k))) :
    PSpace.Incidence f (fun k ↦ U.ι.rawMap (s k)) ∧ (I.comap U.ι).IsCartier := by
  have hr : ∀ k, (1 : X.Line).Reg (s k) := fun k x ↦ (hs k x).line
  refine incidence_cartier_of_ker (X.homOfLE h) (ker_homOfLE_of_dense h hd) f
    (fun k ↦ (hr k).pull U.ι) (stalk_comap_span hI U.ι) ?_
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap, X.homOfLE_ι]
  exact hc

/-- On an integral base any nonempty smaller open works. Only the projective
component `a ≫ j` of the given section is needed. -/
theorem cartier_on_of_hasCoords [IsIntegral X] (h : W ≤ U) (hne : (W : Set X).Nonempty)
    (a : U.toScheme ⟶ Y) (j : Y ⟶ PSpace σ) (s : σ → X.Raw)
    (hs : ∀ k x, X.RegAt x (s k)) (I : X.IdealSheafData)
    (hI : ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x))
    (hc : PSpace.HasCoords (X.homOfLE h ≫ a ≫ j) (fun k ↦ W.ι.rawMap (s k))) :
    (I.comap U.ι).IsCartier :=
  (incidence_cartier_of_dense h (W.isOpen.dense hne) (a ≫ j) s hs I hI hc).2

/-- The locus without a Cartier neighbourhood is contained in the boundary.
This does not assert that the support of the ideal misses `U`. -/
theorem nonCartier_subset {I : X.IdealSheafData} (hc : (I.comap U.ι).IsCartier) :
    {x : X | ¬ ∃ O : X.Opens, x ∈ O ∧ (I.comap O.ι).IsCartier} ⊆ (U : Set X)ᶜ := by
  intro x bad hx
  exact bad ⟨U, hx, hc⟩

/-- The stalkwise version, in the original local rings of `X`. -/
theorem nonPrincipalCartier_subset {I : X.IdealSheafData} (hc : (I.comap U.ι).IsCartier) :
    {x : X | ¬ PrincipalCartier (I.stalk x)} ⊆ (U : Set X)ᶜ := by
  intro x bad hx
  let y : U.toScheme := ⟨x, hx⟩
  have hy := hc.principal y
  rw [stalk_comap] at hy
  exact bad (PrincipalCartier.of_map _ (U.ι.bijective_mapOs y) hy)

/-- In particular the blowup is unchanged over `U`, even where all `s k` vanish. -/
theorem blowup_isIso_on {I : X.IdealSheafData} (hc : (I.comap U.ι).IsCartier) :
    IsIso (I.π ∣_ U) :=
  (I.isBlowup_π.restrict U).isIso_of_isCartier hc

#check incidence_cartier_of_dense
#check cartier_on_of_hasCoords
#check nonCartier_subset
#check nonPrincipalCartier_subset
#check blowup_isIso_on
#print axioms incidence_cartier_of_ker
#print axioms ker_homOfLE_of_dense
#print axioms incidence_cartier_of_dense
#print axioms cartier_on_of_hasCoords
#print axioms nonCartier_subset
#print axioms nonPrincipalCartier_subset
#print axioms blowup_isIso_on

end Positive.TheoremSix.Incidence49
end
