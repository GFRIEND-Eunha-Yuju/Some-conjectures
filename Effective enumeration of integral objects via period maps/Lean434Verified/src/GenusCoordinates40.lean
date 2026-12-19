import DengFilteredBoundaryBasis
import DengVariableDual
import DengGraphDegreeFree

/-! # Holomorphic change of frame for filtered readings

Fibrewise bases of liftable columns give all the required holomorphic
expansions. No holomorphicity of the ambient projected columns is used.
The only holomorphic probes occur in a filtered coordinate chart.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
open private punctured_near punctured_locally from DengFilteredBoundaryBasis
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {κ : Type} [Fintype κ] {v : κ → OffOn D U → E}

/-- The chart dimension and the column index type need not be supplied with
an identification. The basis at the centre determines one, including rank zero. -/
theorem expansion_in_liftable_basis {p : OffOn D U} {d : ℕ}
    (A : OffOn D U → E →ₗ[ℂ] (Fin d → ℂ))
    (hbij : ∀ᶠ q in 𝓝 p, Function.Bijective ((A q).domRestrict (C.valueSpace q)))
    (hhol : ∀ᶠ q in 𝓝 p, ∀ s, C.LiftAt s q → ∀ i, HolAt (fun u ↦ A u (s u) i) q)
    (hv : ∀ᶠ q in 𝓝 p, ∃ B : Basis κ ℂ (C.valueSpace q),
      ∀ j, (B j).val = v j q ∧ C.LiftAt (v j) q)
    (s : OffOn D U → E) (hs : ∀ᶠ q in 𝓝 p, C.LiftAt s q) :
    ∃ t : κ → OffOn D U → ℂ, (∀ i, HolAt (t i) p) ∧ ∀ᶠ q in 𝓝 p, ∑ i, t i q • v i q = s q := by
  classical
  obtain ⟨B,_⟩ := hv.self_of_nhds
  let b := B.map (LinearEquiv.ofBijective _ hbij.self_of_nhds)
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin d))
  let R := LinearEquiv.funCongrLeft ℂ ℂ e
  let w := fun j q ↦ R (A q (v j q))
  have hw : ∀ᶠ q in 𝓝 p, Submodule.span ℂ (Set.range fun j ↦ w j q) = ⊤ := by
    filter_upwards [hv,hbij] with q hq hA
    obtain ⟨Bq,hB⟩ := hq
    let f := (LinearEquiv.ofBijective _ hA).trans R
    have eq : (fun j ↦ w j q) = ⇑(Bq.map f) := by
      funext j
      rw [Basis.map_apply]
      change R (A q (v j q)) = R (A q (Bq j).val)
      rw [(hB j).1]
    rw [eq]; exact Basis.span_eq _
  obtain ⟨t,ht,hol⟩ := exists_hol_frame_coefficients_of_span (v := w)
    (s := fun q ↦ R (A q (s q))) hw (fun j i ↦ by
      filter_upwards [hv,hhol] with q hq hh
      obtain ⟨_,hB⟩ := hq
      exact hh _ (hB j).2 (e i)) (fun i ↦ by
      filter_upwards [hs,hhol] with q hq hh using hh _ hq (e i))
  · refine ⟨t,fun i ↦ (hol i).self_of_nhds,?_⟩
    filter_upwards [hv,hbij,hs,ht] with q hvq hq hsq he
    obtain ⟨_,hB⟩ := hvq
    have hm := (C.valueSpace q).sum_mem (t := Finset.univ) fun j _ ↦
      (C.valueSpace q).smul_mem (t j q) (hB j).2.mem_valueSpace
    suffices h : (⟨_,hm⟩ : C.valueSpace q) = ⟨s q,hsq.mem_valueSpace⟩ from congrArg Subtype.val h
    apply hq.1
    apply R.injective
    change R (A q (∑ j, t j q • v j q)) = R (A q (s q))
    simp only [map_sum,map_smul]; exact he.symm

/-- Uniformly close the boundary basis test with a punctured chart, a
liftable basis and the two metric inequalities for one slow function. -/
theorem freeAt_of_liftable_basis (hD : OAI.NumberTheory.Vojta.Geometry.SNC Y.π D)
    (hU : IsOpen U) (hy : y ∈ U)
    (chart : ∀ p : OffOn D U, ∃ (d : ℕ) (A : OffOn D U → E →ₗ[ℂ] (Fin d → ℂ)),
      ∀ᶠ q in 𝓝 p, Function.Bijective ((A q).domRestrict (C.valueSpace q)) ∧
        ∀ s, C.LiftAt s q → ∀ i, HolAt (fun u ↦ A u (s u) i) q)
    (hv : ∀ᶠ p in punctOn D y U, ∃ B : Basis κ ℂ (C.valueSpace p),
      ∀ j, (B j).val = v j p ∧ C.LiftAt (v j) p)
    {K : OffOn D U → ℝ}
    (hslow : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) K)
    (hb : ∀ᶠ p in punctOn D y U, (∀ j, ‖C.metric p (v j p)‖ ≤ K p) ∧
      ∀ u : κ → ℂ, ‖u‖ ≤ K p * ‖∑ j, u j • C.metric p (v j p)‖) : C.toMod.FreeAt y κ := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  obtain ⟨a⟩ := equation_exists hD.isCartier y
  refine freeAt_of_boundary_inverse (C := C) (v := v) hD hU hy a ?_ ?_
    (hb.mono fun _ h ↦ h.2) (hslow.self_of_nhds a)
  · intro j
    refine ⟨hv.mono fun _ h ↦ (h.choose_spec j).2,?_⟩
    filter_upwards [hslow,punctured_near hb] with z hz hk b
    exact (hz b).mono (hk.mono fun _ h ↦ h.1 j)
  filter_upwards [punctured_locally hv] with p hp
  obtain ⟨_,A,hA⟩ := chart p
  exact expansion_in_liftable_basis A (hA.mono fun _ h ↦ h.1) (hA.mono fun _ h ↦ h.2) hp

end Positive.Active.Deng.FilteredReadings
end
