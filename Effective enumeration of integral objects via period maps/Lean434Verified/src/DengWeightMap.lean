import DengWeightStalk

/-! # The stalk injection of Deng (6.3) in a local trivialisation

The source is free over the upstairs analytic local ring. The target is the
zero-weight growth module on the punctured fibre; in particular no regularity
of the metric along the divisor is presumed. Invertibility of a frame on the
complement suffices for injectivity, without a growth bound on its dual. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ : Type*} [Fintype ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn D U → κ → ℂ} {s : OffOn D U → κ → ℂ}

/-- The frame map, extended linearly over the full local ring. -/
def weightMap (hv : ∀ i, WeightNear m y (v i)) :
    (ι → HolOs y) →ₗ[HolOs y] weightStalk m y where
  toFun u := ∑ i, u i • (⟨↑(v i), v i, hv i, rfl⟩ : weightStalk m y)
  map_add' u w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum, mul_smul]

theorem weightMap_apply (hv : ∀ i, WeightNear m y (v i)) (u : ι → HolOs y) :
    (weightMap hv u).val = (↑(fun p : OffOn D U => ∑ i, (u i).rep p.val.val • v i p) :
      Germ (punctOn D y U) (κ → ℂ)) := by
  change (↑(∑ i, u i • (⟨↑(v i), v i, hv i, rfl⟩ : weightStalk m y)) :
    Germ (punctOn D y U) (κ → ℂ)) = _
  rw [Submodule.coe_sum]
  let t (i : ι) (p : OffOn D U) := (u i).rep p.val.val • v i p
  have hsum : (fun p : OffOn D U => ∑ i, (u i).rep p.val.val • v i p) = ∑ i, t i := by
    funext p; rw [Finset.sum_apply]
  rw [hsum]
  change _ = Germ.coeAddHom (punctOn D y U) (∑ i, t i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Germ.coe_smul' (l := punctOn D y U) (fun p => (u i).rep p.val.val) (v i)).symm

/-- Independence need only hold on the punctured germ. -/
theorem weightMap_injective (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hv : ∀ i, WeightNear m y (v i))
    (hi : ∀ᶠ p in punctOn D y U, LinearIndependent ℂ (fun i => v i p)) :
    Function.Injective (weightMap hv) := by
  intro u w he
  have h := congrArg Subtype.val he
  rw [weightMap_apply, weightMap_apply] at h
  funext i
  apply punctureHom_injective hD hU hy
  apply Germ.coe_eq.mpr
  filter_upwards [hi, Germ.coe_eq.mp h] with p hp heq
  exact Fintype.linearIndependent_iffₛ.mp hp (fun j => (u j).rep p.val.val)
    (fun j => (w j).rep p.val.val) heq i

section FullFrame
variable [DecidableEq ι]
  {m' : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {w : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}

/-- The dual growth bound upgrades membership to surjectivity of a square
frame. This is *not* used to deduce injectivity for a pulled-back frame. -/
theorem weightMap_surjective (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hw : ∀ i, ZeroWeight m' (w i))
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, d i p (m' p (w j p)) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
      ‖d i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    Function.Surjective (weightMap (fun i => (hw i).near (hU.mem_nhds hy))) := by
  rintro ⟨g, s, hs, rfl⟩
  obtain ⟨u, hu, -⟩ := (slow_iff_unique_snc_basis (s := s) hD hU hy a hw
    (fun k => hs.1.mono fun _ hp => hp k) hd hb).mp (hs.2.self_of_nhds a)
  refine ⟨u, Subtype.ext ?_⟩
  rw [weightMap_apply]
  exact Germ.coe_eq.mpr (hu.mono fun _ h => h.symm)
end FullFrame

section Pullback
variable {Z : SchFT ℂ} {μ : Z ⟶ Y} {W : Set Z.ratPt} {z : Z.ratPt}

/-- Restrict the metric and section along the open part of the map. -/
theorem ZeroWeight.pullback (hs : ZeroWeight m s) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) (hW : IsOpen W) (h : Set.MapsTo μ.pt W U) :
    ZeroWeight (V := fun p => V (restrictMapOn μ D h p))
      (fun p => m (restrictMapOn μ D h p)) (fun p => s (restrictMapOn μ D h p)) := by
  refine ⟨fun k p => (hs.hol k _).comp (hol_down h p), ?_⟩
  intro x hx b
  obtain ⟨a⟩ := equation_exists hc (μ.pt x)
  obtain ⟨N, hN, hp⟩ := reduced_power μ hD
  obtain ⟨C, hC, hbound⟩ := a.local_bound b hp
  have ht := punctOn_val (μ.hom ⁻¹' D) x W
  exact (hs.slow _ (h hx) a).pullback_dvd (punctOn_map μ D x h) hC hN
    (ht.eventually ((punct_val _ _).eventually (b.pos (hD.preimage μ.hom.continuous))))
    (ht.eventually ((punct_nhds _ _).eventually hbound))

/-- Local injection (6.3) for a frame of the downstairs extension. The
formula on representatives specifies the map completely. No dual hypothesis,
choice of coordinates or local multiplicity computation is required. -/
theorem pullback_weight_inclusion (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D))
    (hW : IsOpen W) (hz : z ∈ W) (h : Set.MapsTo μ.pt W U)
    (hv : ∀ i, ZeroWeight m (v i)) (hi : ∀ p, LinearIndependent ℂ (fun i => v i p)) :
    ∃! F : (ι → HolOs z) →ₗ[HolOs z]
        weightStalk (V := fun p => V (restrictMapOn μ D h p)) (fun p => m (restrictMapOn μ D h p)) z,
      Function.Injective F ∧ ∀ u, (F u).val =
        (↑(fun p : OffOn (μ.hom ⁻¹' D) W =>
          ∑ i, (u i).rep p.val.val • v i (restrictMapOn μ D h p)) :
          Germ (punctOn (μ.hom ⁻¹' D) z W) (κ → ℂ)) := by
  have hnear := fun i => ((hv i).pullback hD.isClosed hD.isCartier hW h).near (hW.mem_nhds hz)
  refine ⟨weightMap hnear, ⟨weightMap_injective hZ hW hz hnear
    (Eventually.of_forall fun p => hi _), weightMap_apply hnear⟩, ?_⟩
  intro G hG
  apply LinearMap.ext
  intro u
  exact Subtype.ext ((hG.2 u).trans (weightMap_apply hnear u).symm)
end Pullback

#print axioms weightMap_injective
#print axioms weightMap_surjective
#print axioms ZeroWeight.pullback
#print axioms pullback_weight_inclusion
end Positive.Active.Deng
end
