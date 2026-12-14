import Q473.DepthBridge.ActualFamily
import Q473.DepthBridge.GeometricQuotient
import Q473.DepthBridge.ProductCount
import Q473.DepthBridge.RealCorners
import Q473.DepthBridge.PointBlocks
import Q473.DepthBridge.LayerBlocks
import Q473.DepthBridge.PairRepresentation
import Q473.DepthBridge.QuotientKernel
import Q473.PrimeBridge.TorusAction
import Q473.PrimeBridge.ReindexTorus

/-! The product of a power and its actual quotient. Coordinates on the
source are the same as those defining the Galois representation. -/

noncomputable section
namespace Q473.DepthBridge
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge Q473.Limit

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
  (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
  (data : ∀ i, TorusAction i (ρ i))

private theorem source_torsion (i : Member g d) (n : ℕ) (hn : 0 < n)
    (t : TorusAction i (ρ i)) :
    {x : i.variety.Points | n • x = 0}.Finite ∧
      {x : i.variety.Points | n • x = 0}.ncard ≤ n ^ (2 * g) := by
  obtain ⟨hf, hc⟩ := i.variety.division_card_eq t.embedding t.torus n hn
  rw [i.dimension] at hc
  refine ⟨Set.finite_coe_iff.mp hf, ?_⟩
  rw [Set.ncard_def]
  exact hc.le

theorem individual_of_products
    (geometry : ProductGeometry) (quotients : HasFiniteQuotients)
    (comparison : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      ∃ ι : AlgebraicClosure K →+* ℂ,
        Nonempty (A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))) :
    IndividualQuotients ρ
      (familyRepresentation (fun i => memberEndGroup i) (torusFamily ρ data)) := by
  intro i p hp c V _ _ F hF hfix _ r hr k hk S hS hstable
  obtain ⟨W, hW⟩ := hS
  let C := torusFamily ρ data i p c
  let L := stablePointGroup C k W
  have hsv := stablePointGroup_invariant (torusFamily ρ data) i p c V F hfix r k hk S W hW hstable
  obtain ⟨hfin, hann⟩ := stablePointGroup_finite C k W
  letI : FiniteDimensional i.K F := hF
  letI : NumberField F := NumberField.of_module_finite i.K F
  obtain ⟨X⟩ := geometry.base i.variety F hF
  obtain ⟨P⟩ := geometry.power X.variety r hr
  have hP : P.variety.dim = r * g := by rw [P.dim, X.dim, i.dimension]
  obtain ⟨B, f, u, hB, hf, hker, hu⟩ :=
    quotient_factors quotients P.variety (powerEquiv X P) L hfin
      (powerEquiv_stable X P L hsv) (p^k) hann
  obtain ⟨D⟩ := geometry.prod P.variety B
  obtain ⟨e, q, q', hcorner, he, hq⟩ := real_corners X P D f u hf (p^k) hu
  let E := splitEquiv X P D
  obtain ⟨ι, ⟨torus⟩⟩ := comparison B
  have hcard : Fintype.card (Fin r × Fin (2*g)) = 2 * B.dim := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hB, hP]
    ac_rfl
  obtain ⟨U⟩ := nonempty_layer_coordinates B ι torus p (Fin r × Fin (2*g)) hcard
  let T := fixedEndRing D.variety ⊥
  obtain ⟨act, hproj, hact⟩ := pair_representation T E C U e he
  refine ⟨D.variety, ?_, e, q, q', act, pairLayers E C U, hcorner, hproj,
    pairLayers_injective E C U, hact, ?_, ?_, ?_⟩
  · rw [D.dim, hB, hP, two_mul]
  · intro n hn
    obtain ⟨h1, h2⟩ := source_torsion ρ i n hn (data i)
    exact projected_torsion_bound E e.val he n hn h1 h2
  · apply pair_kernel E C U k S W hW q.val
    intro z
    rw [hq, hker, AddEquiv.apply_symm_apply]
  · exact layer_blocks E C U T (ρ i) c (fun f => f.val)
      (torusFamily_action ρ data i p c) act hact (point_blocks X P D)

end Q473.DepthBridge
