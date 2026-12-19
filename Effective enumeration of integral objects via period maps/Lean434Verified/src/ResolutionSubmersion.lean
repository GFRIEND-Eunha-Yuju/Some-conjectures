import SmoothHorizontality
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Generic submersions for the dominating component in §4.1

For a dominant morphism of integral varieties in characteristic zero we prove smoothness
at the generic point using the extension of function fields. On complex points the smooth
locus is dense and has open dense image. The local sections there split the differential
in arbitrary holomorphic charts. This is the projection to the smooth test variety in
Lemma 4.1, which can have positive relative dimension and need not be birational.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology TopologicalSpace Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.HorizontalDescent Positive.HorizontalExtension

namespace Positive.ResolutionSubmersion

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
  {f : Y ⟶ X} {s : (Sp K).pt ℂ}

section Generic

variable [CharZero K] [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType π]
  [LocallyOfFiniteType f]

private theorem field_generic (Z : Scheme.{0}) [IsIntegral Z] :
    IsField (Z.Os (genericPoint Z)) :=
  isField_stalk_of_closure_mem_irreducibleComponents Z _
    (by simp [irreducibleComponents_eq_singleton])

/-- Dominance identifies the image of the generic point. The induced local homomorphism
is an essentially finite type extension of fields with perfect base. -/
theorem smoothAt_genericPoint (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (hd : DenseRange f) : f.SmoothAt (genericPoint Y) := by
  have hi := (genericPoint_spec Y).image f.continuous
  rw [image_univ, hd.closure_range] at hi
  have he := hi.eq (genericPoint_spec X)
  have ht : IsField (X.Os (f (genericPoint Y))) := by rw [he]; exact field_generic X
  let := ht.toField
  let := (field_generic Y).toField
  let φ := (π.pt (X.ptOs (f (genericPoint Y)))).toRingHom
  have : CharZero (X.Os (f (genericPoint Y))) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := K) (φ.injective (by
      rw [map_natCast, map_natCast]; exact h))⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  exact ⟨f.fpAt _, RingHom.FormallySmooth.of_perfectField (f.fpAt _).essFiniteType⟩

/-- In the analytic topology both the smooth locus upstairs and its image downstairs
are open dense. There is no assumption about the other points in a given fibre. -/
theorem smooth_image_open_dense [QuasiCompact f] (s : (Sp K).pt ℂ) (w : f ≫ π = ρ)
    (hd : DenseRange f) :
    let U := {y : ρ.An s | f.SmoothAt y.val.support}
    IsOpen U ∧ Dense U ∧ IsOpen (f.an w '' U) ∧ Dense (f.an w '' U) := by
  have : LocallyOfFiniteType ρ := w ▸ inferInstanceAs (LocallyOfFiniteType (f ≫ π))
  have ho : IsOpen {y : Y | f.SmoothAt y} :=
    isOpen_iff_mem_nhds.mpr fun _ h ↦ Scheme.Hom.SmoothAt.eventually h
  have hu := ho.dense ⟨_, smoothAt_genericPoint π hd⟩
  have hU := ho.preimage (ρ.anSupport s).continuous
  have hD := ρ.dense_anSupport_open s ho hu
  refine ⟨hU, hD, isOpen_iff_mem_nhds.mpr ?_,
    (f.denseRange_an s hd w).dense_image (f.continuous_an w) hD⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← Scheme.Hom.SmoothAt.map_nhds_an (x := y) hy w]
  exact image_mem_map (hU.mem_nhds hy)

end Generic

section Charts

variable {m n : ℕ} {y : ρ.An s} {d : Chart (ρ.An s) (Cn m)} {e : Chart (π.An s) (Cn n)}

/-- Ordinary power-series analyticity of a scheme morphism in analytic charts. -/
theorem chart_analytic (w : f ≫ π = ρ) (hd : y ∈ d.source) (he : f.an w y ∈ e.source) :
    AnalyticAt ℂ (fun z ↦ e (f.an w (d.symm z))) (d y) := by
  have h : HolAt (e ∘ f.an w) (d.symm (d y)) := by
    rw [d.left_inv hd]
    exact (e.regAt he).comp (f.regAt_an w _)
  exact (h.comp (d.symm_regAt (d.map_source hd))).analyticAt

/-- At an algebraically smooth point the actual chart differential is onto. Transport
an analytic section through the given point, using both chart inverses as germs. -/
theorem chart_submersion (w : f ≫ π = ρ) (hy : f.SmoothAt y.val.support)
    (hd : y ∈ d.source) (he : f.an w y ∈ e.source) :
    Function.Surjective (fderiv ℂ (fun z ↦ e (f.an w (d.symm z))) (d y)) := by
  obtain ⟨g, hg, hgy, hsec⟩ := hy.exists_anSection (x := y) w
  let p := fun z ↦ e (f.an w (d.symm z))
  let σ := fun t ↦ d (g (e.symm t))
  have h₁ : HolAt (d ∘ g) (e.symm (e (f.an w y))) := by
    rw [e.left_inv he]
    have hd' : g (f.an w y) ∈ d.source := by rwa [hgy]
    exact (d.regAt hd').comp hg
  have hp : p (d y) = e (f.an w y) := by simp only [p, d.left_inv hd]
  apply surjective_of_section (p := p) (σ := σ) (chart_analytic w hd he)
  · rw [hp]
    exact (h₁.comp (e.symm_regAt (e.map_source he))).analyticAt
  · rw [hp]
    simp only [σ, e.left_inv he, hgy]
  · rw [hp]
    have ht : Tendsto e.symm (𝓝 (e (f.an w y))) (𝓝 (f.an w y)) := by
      simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
    have ht' : Tendsto g (𝓝 (f.an w y)) (𝓝 y) := by
      simpa only [hgy] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually hsec, (ht'.comp ht).eventually (d.eventually_left_inv hd),
      e.eventually_right_inv (e.map_source he)] with t h₁' h₂ h₃
    change f.an w (g (e.symm t)) = e.symm t at h₁'
    change d.symm (d (g (e.symm t))) = g (e.symm t) at h₂
    change e (f.an w (d.symm (d (g (e.symm t))))) = t
    rw [h₂, h₁', h₃]

end Charts

section Descent

variable [CharZero K] [IsIntegral X] [IsIntegral Y] [Smooth π] [LocallyOfFiniteType f]
  [QuasiCompact f] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {M : Model V} {n : ℕ} {x : π.An s}

/-- Descent on a smooth test variety from its dominating component. The filtration is
local on `U`. Only points where the algebraic projection is smooth are tested upstairs.
The required charts exist there by composition with the smooth structure map of `X`. -/
theorem horizontal_of_dominant (w : f ≫ π = ρ) (hd : DenseRange f)
    {U : Set (π.An s)} (hU : IsOpen U) (hx : x ∈ U) (e : Chart (π.An s) (Cn n))
    (he : x ∈ e.source) {F : π.An s → Flag M}
    (hc : ContinuousAt (F ∘ e.symm) (e x))
    (ha : AnalyticAt ℂ (fun t ↦ (F x).chart (F (e.symm t))) (e x))
    (hh : ∀ y : ρ.An s, f.SmoothAt y.val.support → f.an w y ∈ U →
      ∀ {m : ℕ} (d : Chart (ρ.An s) (Cn m)), y ∈ d.source →
        Horizontal (fun z ↦ (F (f.an w (d.symm z))).fil) (d y)) :
    Horizontal (fun t ↦ (F (e.symm t)).fil) (e x) := by
  obtain ⟨_, _, _, hD⟩ := smooth_image_open_dense s w hd
  have hcl := (e.open_source.inter hU).inter_closure ⟨⟨he, hx⟩, hD x⟩
  refine horizontal_of_closure (F := F ∘ e.symm)
    (mem_closure_image (e.continuousAt he) hcl) hc ?_ ?_
  · simpa only [Function.comp_apply, e.left_inv he] using ha
  rintro _ ⟨_, ⟨⟨hs, hu⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
  have hyρ : ρ.SmoothAt y.val.support := by
    have h := Scheme.Hom.SmoothAt.comp hy (π.smoothAt _)
    rw [w] at h
    exact h
  obtain ⟨d, hdy⟩ := hyρ.exists_anChart (x := y)
  let p := fun z ↦ e (f.an w (d.symm z))
  have ht : Tendsto (f.an w ∘ d.symm) (𝓝 (d y)) (𝓝 (f.an w y)) := by
    simpa only [Function.comp_apply, d.left_inv hdy] using
      ((f.continuous_an w).continuousAt.comp (d.symm.continuousAt (d.map_source hdy))).tendsto
  have h : Horizontal ((fun t ↦ (F (e.symm t)).fil) ∘ p) (d y) := by
    apply (hh y hy hu d hdy).congr
    filter_upwards [ht.eventually (e.eventually_left_inv hs)] with z hz
    exact congrArg (fun b ↦ (F b).fil) hz.symm
  have h' := horizontal_of_submersion (φ := p) (chart_analytic w hdy hs)
    (chart_submersion w hy hdy hs) h
  simpa only [p, d.left_inv hdy, Function.comp_apply] using h'

end Descent

end Positive.ResolutionSubmersion
end
