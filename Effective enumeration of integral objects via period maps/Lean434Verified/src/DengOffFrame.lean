import DengHodgePullback

/-! # Pullback of slow-growth frames on the divisor complement

Only the coefficients need values at the centre. The frame, the pulled-back section and
all fibre seminorms live off the boundary. Neither a chosen equation nor a representative
neighbourhood is part of the resulting growth condition. This is a metric statement;
holomorphicity and the identification with the Hodge extension are separate steps.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} {y : Y.ratPt} {z : Z.ratPt}

/-- Complex points of the complement of the entire specified boundary. -/
abbrev Off (E : Set Y.X) := {p : Y.ratPt // p.val.support ∉ E}

/-- Approach the ambient centre from the complement; the centre need not lie in `Off E`. -/
def punct (E : Set Y.X) (y : Y.ratPt) : Filter (Off E) :=
  Filter.comap (fun p : Off E => p.val) (away E y)

/-- Pulling back the excluded set makes the map on complements well-defined. -/
def restrictMap (μ : Z ⟶ Y) (E : Set Y.X) (p : Off (μ.hom ⁻¹' E)) : Off E :=
  ⟨μ.pt p.val, p.property⟩

theorem punct_val (E : Set Y.X) (y : Y.ratPt) :
    Tendsto (fun p : Off E => p.val) (punct E y) (away E y) := tendsto_comap

theorem punct_nhds (E : Set Y.X) (y : Y.ratPt) :
    Tendsto (fun p : Off E => p.val) (punct E y) (𝓝 y) :=
  (punct_val E y).mono_right nhdsWithin_le_nhds

theorem punct_map (μ : Z ⟶ Y) (E : Set Y.X) (z : Z.ratPt) :
    Tendsto (restrictMap μ E) (punct (μ.hom ⁻¹' E) z) (punct E (μ.pt z)) :=
  tendsto_comap_iff.mpr ((away_map μ E z).comp (punct_val _ _))

/-- The same pullback bound as `Slow.pullback_reduced`, without extending the size
function across the divisor. -/
theorem Slow.off_pullback (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z) {d : Off E → ℝ}
    (hd : Slow (punct E (μ.pt z)) (fun p => a.radius p.val) d) :
    Slow (punct (μ.hom ⁻¹' E) z) (fun p => b.radius p.val) (d ∘ restrictMap μ E) := by
  obtain ⟨N, hN, hp⟩ := reduced_power μ hE
  obtain ⟨C, hC, hb⟩ := Equation.local_bound a b hp
  exact hd.pullback_dvd (punct_map μ E z) hC hN
    ((punct_val _ _).eventually (b.pos (hE.preimage μ.hom.continuous)))
    ((punct_nhds _ _).eventually hb)

/-- A finite local expansion in a pulled-back frame of slow sections is slow.
The expansion need only hold as a germ, and no boundary metric is used. -/
theorem Slow.off_frame (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    {ι : Type*} [Fintype ι] {V : Off E → Type*}
    [∀ y, SeminormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    (v : ι → (p : Off E) → V p) (u : ι → Z.ratPt → ℂ)
    (hv : ∀ i, Slow (punct E (μ.pt z)) (fun p => a.radius p.val) fun p => ‖v i p‖)
    (hu : ∀ i, ContinuousAt (u i) z)
    (σ : (p : Off (μ.hom ⁻¹' E)) → V (restrictMap μ E p))
    (he : ∀ᶠ p in punct (μ.hom ⁻¹' E) z, σ p = ∑ i, u i p.val • v i (restrictMap μ E p)) :
    Slow (punct (μ.hom ⁻¹' E) z) (fun p => b.radius p.val) fun p => ‖σ p‖ := by
  have hr := (punct_val _ _).eventually (b.pos (hE.preimage μ.hom.continuous))
  have h := Slow.combination (V := fun p => V (restrictMap μ E p))
    (v := fun i p => v i (restrictMap μ E p)) (u := fun i p => u i p.val)
    (t := fun i => u i z) hr (fun i => (hv i).off_pullback hE a b)
    (fun i => (hu i).tendsto.comp (punct_nhds _ _))
  exact h.mono (he.mono fun _ hp => (congrArg norm hp).le)

/-- For two generators of the same ideal germ, exponent one suffices. This comparison
uses the identity map, not a nonvanishing or unit hypothesis on an extra coefficient. -/
theorem Equation.local_compare (a b : Equation E y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 y, b.radius p ≤ C * a.radius p := by
  have hi : boundaryIdeal ((𝟙 Y : Y ⟶ Y).hom ⁻¹' E) ^ 1 ≤
      (boundaryIdeal E).comap (𝟙 Y : Y ⟶ Y).hom := by
    rw [pow_one, SFT.id_hom, Scheme.IdealSheafData.comap_id]
    exact le_rfl
  have h := fun a' : Equation E ((𝟙 Y : Y ⟶ Y).pt y) =>
    Equation.local_bound (μ := 𝟙 Y) a' b hi
  simp only [pow_one, SFT.pt_id] at h
  exact h a

/-- Equation independence on any parametrized punctured germ, including a local domain. -/
theorem Slow.equation_iff_of_tendsto {X : Type*} {l : Filter X} {f : X → Y.ratPt}
    (hf : Tendsto f l (away E y)) (hE : IsClosed E) (a b : Equation E y) (d : X → ℝ) :
    Slow l (fun p => a.radius (f p)) d ↔ Slow l (fun p => b.radius (f p)) d := by
  have step (a b : Equation E y) (hd : Slow l (fun p => a.radius (f p)) d) :
      Slow l (fun p => b.radius (f p)) d := by
    obtain ⟨C, hC, hb⟩ := a.local_compare b
    refine hd.pullback_dvd (μ := id) tendsto_id hC Nat.one_pos (hf.eventually (b.pos hE)) ?_
    filter_upwards [(hf.mono_right nhdsWithin_le_nhds).eventually hb] with p hp
    rw [pow_one]
    exact hp
  exact ⟨step a b, step b a⟩

theorem Slow.off_equation_iff (hE : IsClosed E) (a b : Equation E y) (d : Off E → ℝ) :
    Slow (punct E y) (fun p => a.radius p.val) d ↔
      Slow (punct E y) (fun p => b.radius p.val) d :=
  Slow.equation_iff_of_tendsto (punct_val E y) hE a b d

variable {U W : Set Y.ratPt}

theorem punct_mem (E : Set Y.X) (hU : U ∈ 𝓝 y) : ∀ᶠ p in punct E y, p.val ∈ U :=
  (punct_nhds E y).eventually hU

theorem punct_inf_principal (E : Set Y.X) (hU : U ∈ 𝓝 y) :
    punct E y ⊓ Filter.principal {p : Off E | p.val ∈ U} = punct E y :=
  inf_eq_left.mpr (Filter.le_principal_iff.mpr (punct_mem E hU))

/-- Representatives agreeing near the centre give the same growth class. -/
theorem Slow.off_germ_iff (a : Equation E y) {d e : Off E → ℝ} (h : d =ᶠ[punct E y] e) :
    Slow (punct E y) (fun p => a.radius p.val) d ↔
      Slow (punct E y) (fun p => a.radius p.val) e :=
  ⟨fun hd => hd.mono (h.mono fun _ he => he.ge), fun he => he.mono (h.mono fun _ hd => hd.le)⟩

/-- Genuine local domains for sections that have no chosen values away from `U`. -/
abbrev OffOn (E : Set Y.X) (U : Set Y.ratPt) := {p : Off E // p.val ∈ U}

def punctOn (E : Set Y.X) (y : Y.ratPt) (U : Set Y.ratPt) : Filter (OffOn E U) :=
  Filter.comap (fun p : OffOn E U => p.val) (punct E y)

theorem punctOn_val (E : Set Y.X) (y : Y.ratPt) (U : Set Y.ratPt) :
    Tendsto (fun p : OffOn E U => p.val) (punctOn E y U) (punct E y) := tendsto_comap

theorem Slow.offOn_equation_iff (hE : IsClosed E) (a b : Equation E y) (d : OffOn E U → ℝ) :
    Slow (punctOn E y U) (fun p => a.radius p.val.val) d ↔
      Slow (punctOn E y U) (fun p => b.radius p.val.val) d :=
  Slow.equation_iff_of_tendsto ((punct_val E y).comp (punctOn_val E y U)) hE a b d

/-- Pullback to a domain covering the filter loses no eventual estimates. -/
theorem Slow.comap_iff_of_mem {X T : Type*} {l : Filter T} {f : X → T}
    (hf : Set.range f ∈ l) (r d : T → ℝ) :
    Slow l r d ↔ Slow (Filter.comap f l) (r ∘ f) (d ∘ f) := by
  have h : Slow (Filter.map f (Filter.comap f l)) r d ↔
      Slow (Filter.comap f l) (r ∘ f) (d ∘ f) := Iff.rfl
  rwa [Filter.map_comap_of_mem hf] at h

/-- Restricting a representative to any neighbourhood (not necessarily open) is reversible. -/
theorem Slow.off_restrict_iff (a : Equation E y) (hU : U ∈ 𝓝 y) (d : Off E → ℝ) :
    Slow (punct E y) (fun p => a.radius p.val) d ↔
      Slow (punctOn E y U) (fun p => a.radius p.val.val) (fun p => d p.val) := by
  have hm : Set.range (fun p : OffOn E U => p.val) ∈ punct E y := by
    filter_upwards [punct_mem E hU] with p hp
    exact ⟨⟨p, hp⟩, rfl⟩
  exact Slow.comap_iff_of_mem hm (fun p => a.radius p.val) d

/-- Shrink the domain of an already-local section without extending it to the complement. -/
theorem Slow.off_shrink_iff (a : Equation E y) (hW : W ∈ 𝓝 y) (hWU : W ⊆ U)
    (d : OffOn E U → ℝ) :
    Slow (punctOn E y U) (fun p => a.radius p.val.val) d ↔
      Slow (punctOn E y W) (fun p => a.radius p.val.val) (fun p => d ⟨p.val, hWU p.property⟩) := by
  let f : OffOn E W → OffOn E U := fun p => ⟨p.val, hWU p.property⟩
  have hm : Set.range f ∈ punctOn E y U := by
    filter_upwards [(punctOn_val E y U).eventually (punct_mem E hW)] with p hp
    exact ⟨⟨p.val, hp⟩, rfl⟩
  have h := Slow.comap_iff_of_mem hm (fun p => a.radius p.val.val) d
  rw [punctOn, Filter.comap_comap] at h
  exact h

/-- Equation independence for the entire downstairs frame, without any finiteness
condition on the index set. -/
theorem Slow.off_frame_equation_iff (hE : IsClosed E) (a b : Equation E y)
    {ι : Type*} {V : Off E → Type*} [∀ p, Norm (V p)] (v : ι → (p : Off E) → V p) :
    (∀ i, Slow (punct E y) (fun p => a.radius p.val) fun p => ‖v i p‖) ↔
      ∀ i, Slow (punct E y) (fun p => b.radius p.val) fun p => ‖v i p‖ :=
  forall_congr' fun i => Slow.off_equation_iff hE a b (fun p => ‖v i p‖)

/-- The local frame condition is unchanged by *both* changing the generator and
restricting to a smaller neighbourhood. The fibres need only exist on the original chart. -/
theorem Slow.offOn_frame_shrink_iff (hE : IsClosed E) (a b : Equation E y)
    (hW : W ∈ 𝓝 y) (hWU : W ⊆ U) {ι : Type*} {V : OffOn E U → Type*}
    [∀ p, Norm (V p)] (v : ι → (p : OffOn E U) → V p) :
    (∀ i, Slow (punctOn E y U) (fun p => a.radius p.val.val) fun p => ‖v i p‖) ↔
      ∀ i, Slow (punctOn E y W) (fun p => b.radius p.val.val)
        fun p => ‖v i ⟨p.val, hWU p.property⟩‖ :=
  forall_congr' fun i => (Slow.offOn_equation_iff hE a b (fun p => ‖v i p‖)).trans
    (Slow.off_shrink_iff b hW hWU (fun p => ‖v i p‖))

variable {T : Set Z.ratPt}

/-- The point in the chart, forgetting only the condition of avoiding the boundary. -/
def OffOn.base (p : OffOn E U) : U := ⟨p.val.val, p.property⟩

theorem punctOn_base (E : Set Y.X) (hy : y ∈ U) :
    Tendsto (OffOn.base (E := E) (U := U)) (punctOn E y U) (𝓝 (⟨y, hy⟩ : U)) :=
  tendsto_subtype_rng.mpr ((punct_nhds E y).comp (punctOn_val E y U))

/-- The morphism on two local charts of the divisor complements. -/
def restrictMapOn (μ : Z ⟶ Y) (E : Set Y.X) (hTU : Set.MapsTo μ.pt T U)
    (p : OffOn (μ.hom ⁻¹' E) T) : OffOn E U :=
  ⟨restrictMap μ E p.val, hTU p.property⟩

theorem punctOn_map (μ : Z ⟶ Y) (E : Set Y.X) (z : Z.ratPt) (hTU : Set.MapsTo μ.pt T U) :
    Tendsto (restrictMapOn μ E hTU) (punctOn (μ.hom ⁻¹' E) z T) (punctOn E (μ.pt z) U) :=
  tendsto_comap_iff.mpr ((punct_map μ E z).comp (punctOn_val _ _ _))

/-- Fully local variant of `Slow.off_frame`. In particular the coefficients need only be
continuous at the centre as functions on the upstairs neighbourhood `T`. There is no
choice of values outside either chart, even for the frame and the normed fibres. -/
theorem Slow.offOn_frame (hE : IsClosed E)
    (a : Equation E (μ.pt z)) (b : Equation (μ.hom ⁻¹' E) z)
    (hT : T ∈ 𝓝 z) (hTU : Set.MapsTo μ.pt T U)
    {ι : Type*} [Fintype ι] {V : OffOn E U → Type*}
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    (v : ι → (p : OffOn E U) → V p) (u : ι → T → ℂ)
    (hv : ∀ i, Slow (punctOn E (μ.pt z) U) (fun p => a.radius p.val.val) fun p => ‖v i p‖)
    (hu : ∀ i, ContinuousAt (u i) (⟨z, mem_of_mem_nhds hT⟩ : T))
    (σ : (p : OffOn (μ.hom ⁻¹' E) T) → V (restrictMapOn μ E hTU p))
    (he : ∀ᶠ p in punctOn (μ.hom ⁻¹' E) z T,
      σ p = ∑ i, u i (OffOn.base p) • v i (restrictMapOn μ E hTU p)) :
    Slow (punctOn (μ.hom ⁻¹' E) z T) (fun p => b.radius p.val.val) fun p => ‖σ p‖ := by
  obtain ⟨N, hN, hp⟩ := reduced_power μ hE
  obtain ⟨C, hC, hb⟩ := Equation.local_bound a b hp
  have ht := punctOn_val (μ.hom ⁻¹' E) z T
  have hr := ht.eventually ((punct_val _ _).eventually (b.pos (hE.preimage μ.hom.continuous)))
  have hg (i : ι) : Slow (punctOn (μ.hom ⁻¹' E) z T) (fun p => b.radius p.val.val)
      (fun p => ‖v i (restrictMapOn μ E hTU p)‖) :=
    (hv i).pullback_dvd (punctOn_map μ E z hTU) hC hN hr
      (ht.eventually ((punct_nhds _ _).eventually hb))
  have h := Slow.combination (V := fun p => V (restrictMapOn μ E hTU p))
    (v := fun i p => v i (restrictMapOn μ E hTU p)) (u := fun i p => u i (OffOn.base p))
    (t := fun i => u i ⟨z, mem_of_mem_nhds hT⟩) hr hg
    (fun i => (hu i).tendsto.comp (punctOn_base _ (mem_of_mem_nhds hT)))
  exact h.mono (he.mono fun _ hp => (congrArg norm hp).le)

#print axioms Slow.off_pullback
#print axioms Slow.off_frame
#print axioms Equation.local_compare
#print axioms Slow.off_equation_iff
#print axioms Slow.off_germ_iff
#print axioms Slow.offOn_equation_iff
#print axioms Slow.off_restrict_iff
#print axioms Slow.off_shrink_iff
#print axioms Slow.off_frame_equation_iff
#print axioms Slow.offOn_frame_shrink_iff
#print axioms Slow.offOn_frame
end Positive.Active.Deng
end
