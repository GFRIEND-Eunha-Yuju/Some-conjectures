import DengPuncturedIdentity

/-! # Faithfulness of the semilinear pullback even at exceptional points

Only one étale point on the irreducible source is needed. On the base the
coordinate functions may have unbounded or even essential singularities; the
punctured identity principle applies without a choice of an adapted frame.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt}

theorem OffOn.open_val (hD : IsClosed D) (hU : IsOpen U) :
    IsOpenEmbedding (fun p : OffOn D U => p.val.val) := by
  have ht : Continuous (fun p : Y.ratPt => p.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  exact (hD.isOpen_compl.preimage ht).isOpenEmbedding_subtypeVal.comp
    (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal

/-- A dense set meets every punctured neighbourhood. -/
theorem punctOn_often {y : Y.ratPt} (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    {P : Y.ratPt → Prop} (hd : Dense {x | P x}) : ∃ᶠ p in punctOn D y U, P p.val.val := by
  have := punctOn_neBot hD.isClosed hD.isCartier hU hy
  intro he
  rw [punctOn, punct, comap_comap, away, eventually_comap, eventually_nhdsWithin_iff] at he
  obtain ⟨p,hp⟩ := (((punct_nhds D y).comp (punctOn_val D y U)).eventually he.eventually_nhds).exists
  have hf : ∃ᶠ q in 𝓝 p, P q.val.val := by
    rw [← frequently_map (m := fun q : OffOn D U => q.val.val),
      (OffOn.open_val hD.isClosed hU).map_nhds_eq]
    exact mem_closure_iff_frequently.mp (hd _)
  obtain ⟨q,hq,hq'⟩ := (hf.and_eventually ((hol_val_val p).continuousAt.tendsto.eventually hp)).exists
  exact hq' q.val.property q rfl hq

/-- Analytic identity can be tested by pullback along the punctured map. -/
theorem offOn_pull_eq [IrreducibleSpace Z.X] (he : ∃ p, μ.hom.EtaleAt p)
    (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D)) (hU : IsOpen U) (hW : IsOpen W)
    (hz : z ∈ W) (h : Set.MapsTo μ.pt W U) {f g : OffOn D U → ℂ}
    (hf : ∀ᶠ p in punctOn D (μ.pt z) U, HolAt f p)
    (hg : ∀ᶠ p in punctOn D (μ.pt z) U, HolAt g p)
    (heq : f ∘ restrictMapOn μ D h =ᶠ[punctOn (μ.hom ⁻¹' D) z W] g ∘ restrictMapOn μ D h) :
    f =ᶠ[punctOn D (μ.pt z) U] g := by
  apply offOn_identity hD hU (h hz) hf hg
  apply (punctOn_map μ D z h).frequently
  rw [EventuallyEq, punctOn, punct, comap_comap, away, eventually_comap,
    eventually_nhdsWithin_iff] at heq
  have ht := (punct_nhds (μ.hom ⁻¹' D) z).comp (punctOn_val _ _ W)
  have hd := punctOn_often hZ hW hz (P := fun p => HolIsoAt μ.pt p) (dense_local_iso he)
  refine (hd.and_eventually (ht.eventually heq.eventually_nhds)).mono ?_
  rintro p ⟨hop,hp⟩
  have hm : Filter.map (restrictMapOn μ D h) (𝓝 p) = 𝓝 (restrictMapOn μ D h p) := by
    have ho := OffOn.open_val hD.isClosed hU
    apply Filter.map_injective ho.injective
    rw [ho.map_nhds_eq, Filter.map_map]
    change Filter.map (μ.pt ∘ fun q : OffOn (μ.hom ⁻¹' D) W => q.val.val) (𝓝 p) = 𝓝 (μ.pt p.val.val)
    rw [← Filter.map_map, (OffOn.open_val hZ.isClosed hW).map_nhds_eq, hop.map_nhds_eq]
  rw [← hm, EventuallyEq, eventually_map]
  filter_upwards [(hol_val_val p).continuousAt.tendsto.eventually hp] with q hq
  exact hq q.val.property q rfl

/-- No generators or estimates on the base extension are used for this map.
This is injectivity before tensoring, not preservation of arbitrary injections. -/
theorem weightPull_injective [IrreducibleSpace Z.X] (he : ∃ p, μ.hom.EtaleAt p)
    (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D)) (hU : IsOpen U) (hW : IsOpen W)
    (hz : z ∈ W) (h : Set.MapsTo μ.pt W U) {κ : Type*} [Finite κ]
    {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) :
    Function.Injective (weightPull m z hD.isClosed hD.isCartier h) := by
  rintro ⟨_,s,hs,rfl⟩ ⟨_,t,ht,rfl⟩ heq
  have eq : s ∘ restrictMapOn μ D h =ᶠ[punctOn (μ.hom ⁻¹' D) z W] t ∘ restrictMapOn μ D h :=
    Germ.coe_eq.mp (congrArg Subtype.val heq)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have hh (i : κ) : ∀ᶠ p in punctOn D (μ.pt z) U, s p i = t p i := by
    apply offOn_pull_eq (f := fun p => s p i) (g := fun p => t p i) he hD hZ hU hW hz h
      (hs.1.mono fun _ hp => hp i) (ht.1.mono fun _ hp => hp i)
    exact eq.mono fun _ hp => congrFun hp i
  exact (eventually_all.mpr hh).mono fun _ hp => funext hp

#print axioms punctOn_often
#print axioms offOn_pull_eq
#print axioms weightPull_injective
end Positive.Active.Deng
end
