import DengOffFrame
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-! # Local holomorphic-section map in Deng (6.3)

On a trivializing open, pull a frame back and allow arbitrary holomorphic
coefficients upstairs. The resulting sections are holomorphic on the open
complement and satisfy the zero-weight growth condition for every reduced
equation. Pointwise independence on the complement suffices for injectivity
on the *whole* open. No boundary values of a frame or of its metric are used.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4800
namespace Positive.Active.Deng

variable {Y Z : SchFT ℂ} {E : Set Y.X} {D : Set Z.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {ι κ : Type*}

theorem hol_val_val (p : OffOn D W) : HolAt (fun q : OffOn D W => q.val.val) p := by
  have a : HolAt (fun q : OffOn D W => q.val) p := regAt_subtype_val
  have b : HolAt (fun q : Off D => q.val) p.val := regAt_subtype_val
  exact b.comp a

theorem hol_incl (p : OffOn D W) : HolAt OffOn.base p :=
  regAt_subtype.mpr (hol_val_val p)

theorem hol_down (h : Set.MapsTo μ.pt W U) (p : OffOn (μ.hom ⁻¹' E) W) :
    HolAt (restrictMapOn μ E h) p :=
  regAt_subtype.mpr (regAt_subtype.mpr
    ((μ.regAt_pt p.val.val).comp (f := fun q : OffOn (μ.hom ⁻¹' E) W => q.val.val) (x := p) (hol_val_val p)))

theorem dense_incl (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier) (hW : IsOpen W) :
    DenseRange (OffOn.base : OffOn D W → W) := by
  have hd : Dense Dᶜ := by
    refine hc.dense_compl.mono ?_
    intro x hp he
    exact hp ((mem_support_boundaryIdeal hD).mpr he)
  have hp := Z.dense_complex_pt_open (Sp.pt (.id ℂ)) hD.isOpen_compl hd
  intro z
  rw [mem_closure_iff]
  intro o ho hz
  obtain ⟨_, ⟨p, hpo, rfl⟩, h⟩ := mem_closure_iff.mp (hp z.val) _
    (hW.isOpenEmbedding_subtypeVal.isOpenMap o ho) ⟨z, hz, rfl⟩
  exact ⟨p, hpo, ⟨⟨⟨p.val, h⟩, p.property⟩, rfl⟩⟩

/-- Coordinates in a holomorphic trivialization on the complement. The linear map
into the normed fibre may vary arbitrarily and need not extend to the boundary. -/
structure ZeroWeight {V : OffOn E U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℂ (V p)] (m : (p : OffOn E U) → (κ → ℂ) →ₗ[ℂ] V p)
    (s : OffOn E U → κ → ℂ) : Prop where
  hol : ∀ j p, HolAt (fun x => s x j) p
  slow : ∀ y ∈ U, ∀ a : Equation E y, Slow (punctOn E y U)
    (fun p => a.radius p.val.val) (fun p => ‖m p (s p)‖)

variable {V : OffOn E U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn E U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s t : OffOn E U → κ → ℂ}

theorem ZeroWeight.add (hs : ZeroWeight m s) (ht : ZeroWeight m t) :
    ZeroWeight m (s + t) := by
  refine ⟨fun j p => (hs.hol j p).add (ht.hol j p), ?_⟩
  intro y hy a
  apply ((hs.slow y hy a).add (ht.slow y hy a)).mono
  filter_upwards with p
  rw [Pi.add_apply, map_add]
  exact norm_add_le _ _

theorem ZeroWeight.mul (hs : ZeroWeight m s) {f : U → ℂ} (hf : ∀ y, HolAt f y) :
    ZeroWeight m (fun p => f (OffOn.base p) • s p) := by
  refine ⟨fun j p => ((hf _).comp (hol_incl p)).mul (hs.hol j p), ?_⟩
  intro y hy a
  let z : U := ⟨y, hy⟩
  have ht := (hf z).continuousAt.tendsto.comp (punctOn_base E z.property)
  simp only [map_smul, norm_smul]
  exact (hs.slow y hy a).bounded_mul (B := ‖f z‖ + 1) (by positivity)
    ((ht.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)
    (Eventually.of_forall fun _ => norm_nonneg _)

variable [Fintype ι]

def expand (h : Set.MapsTo μ.pt W U) (v : ι → OffOn E U → κ → ℂ)
    (u : ι → W → ℂ) (p : OffOn (μ.hom ⁻¹' E) W) : κ → ℂ :=
  ∑ i, u i (OffOn.base p) • v i (restrictMapOn μ E h p)

theorem zeroWeight_expand (hE : IsClosed E) (hc : (boundaryIdeal E).IsCartier)
    (hW : IsOpen W) (h : Set.MapsTo μ.pt W U) {v : ι → OffOn E U → κ → ℂ}
    (hv : ∀ i, ZeroWeight m (v i)) {u : ι → W → ℂ} (hu : ∀ i z, HolAt (u i) z) :
    ZeroWeight (V := fun p => V (restrictMapOn μ E h p)) (fun p => m (restrictMapOn μ E h p)) (expand h v u) := by
  constructor
  · intro j p
    simp only [expand, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact RegAt.sum (f := fun i q => u i (OffOn.base q) * v i (restrictMapOn μ E h q) j)
      fun i _ => ((hu i _).comp (hol_incl p)).mul (((hv i).hol j _).comp (hol_down h p))
  intro z hz b
  obtain ⟨a⟩ := equation_exists hc (μ.pt z)
  exact Slow.offOn_frame hE a b (hW.mem_nhds hz) h
    (fun i p => m p (v i p)) u (fun i => (hv i).slow _ (h hz) a)
    (fun i => (hu i _).continuousAt) (fun p => m _ (expand h v u p))
    (Eventually.of_forall fun p => by simp only [expand, map_sum, map_smul])

theorem expand_injective (hE : IsClosed E) (hd : (boundaryIdeal (μ.hom ⁻¹' E)).IsCartier)
    (hW : IsOpen W) (h : Set.MapsTo μ.pt W U) {v : ι → OffOn E U → κ → ℂ}
    (hi : ∀ p, LinearIndependent ℂ (fun i => v i p))
    {u u' : ι → W → ℂ} (hu : ∀ i z, HolAt (u i) z) (hu' : ∀ i z, HolAt (u' i) z)
    (he : expand h v u = expand h v u') : u = u' := by
  funext i
  apply (dense_incl (hE.preimage μ.hom.continuous) hd hW).equalizer
    (continuous_iff_continuousAt.mpr fun z => (hu i z).continuousAt)
    (continuous_iff_continuousAt.mpr fun z => (hu' i z).continuousAt)
  funext p
  exact Fintype.linearIndependent_iffₛ.mp (hi (restrictMapOn μ E h p))
    (fun j => u j (OffOn.base p)) (fun j => u' j (OffOn.base p)) (congrFun he p) i

#print axioms dense_incl
#print axioms zeroWeight_expand
#print axioms expand_injective
end Positive.Active.Deng
end
