import ResolutionFinite

/-!
# Arrow charts on the modifications in Theorem 6.1

Keep the prescribed representatives on both ends.  The equality checked on
atlas arrows implies a single integral change of marking on each connected
open of the smooth arrow space, including opens meeting exceptional fibres.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res.Glue Positive.ResolutionAnalytic Positive.ResolutionGerms Positive.ResolutionFinite

namespace Positive.ResolutionArrows

variable {K : Type} [Field K] {A E X Y R T : Scheme.{0}} {s : (Sp K).pt ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}

section Analytic

variable {ξ : X ⟶ Sp K} {η : Y ⟶ Sp K} {σ : T ⟶ Sp K} [Smooth σ]
  {F : ξ.An s → Flag M} {U : Set (ξ.An s)} {D : Set (σ.An s)}

/-- Pull back the specified flag, even when the endpoint map loses rank. -/
theorem horizontal_along (a : T ⟶ X) (wa : a ≫ ξ = σ)
    (hf : HorizontalInCharts F U) (hsu : MapsTo (a.an wa) D U) :
    HorizontalInCharts (F ∘ a.an wa) D := by
  intro z hz
  obtain ⟨d, hd⟩ := (σ.smoothAt z.val.support).hasDim_an (x := z)
  obtain ⟨_, c, hc, hh⟩ := hf _ (hsu hz)
  let ψ := a.an (s := s) wa ∘ d.symm
  have hψ : HolAt ψ (d z) := (a.regAt_an wa _).comp (d.symm_regAt (d.map_source hd))
  have he : ψ (d z) = a.an wa z := congrArg (a.an wa) (d.left_inv hd)
  have hs : ψ (d z) ∈ c.source := he.symm ▸ hc
  have ha := ((c.regAt hs).comp hψ).analyticAt
  have hl : Horizontal (fun t ↦ (F (c.symm t)).fil) ((c ∘ ψ) (d z)) := by
    rwa [Function.comp_apply, he]
  refine ⟨_, d, hd, ?_⟩
  apply (hl.comp (φ := c ∘ ψ) (z := d z) ha).congr
  filter_upwards [hψ.continuousAt.eventually (c.eventually_left_inv hs)] with t ht
  exact congrArg (fun x ↦ (F x).fil) ht

variable [FiniteDimensional ℂ V] {u : ξ.An s → Set (Fil V)} {v : η.An s → Set (Fil V)}

/-- One marking on an entire connected arrow chart, for arbitrary choices of patches. -/
theorem transition_on (a : T ⟶ X) (wa : a ≫ ξ = σ) (b : T ⟶ Y) (wb : b ≫ η = σ)
    (i : Patch M u) (k : Patch M v) (ho : IsOpen D) (hc : _root_.IsConnected D)
    (hi : MapsTo (a.an wa) D i.domain) (hk : MapsTo (b.an wb) D k.domain)
    (he : ∀ z ∈ D, u (a.an wa z) = v (b.an wb z)) :
    ∃ g : Marking M, ∀ z ∈ D, i.flags (a.an wa z) = move g (k.flags (b.an wb z)) := by
  apply overlap ho hc (horizontal_along a wa i.horizontal hi) (horizontal_along b wb k.horizontal hk)
  intro z hz
  exact (i.projects _ (hi hz)).trans ((he z hz).trans (k.projects _ (hk hz)).symm)

/-- The change of marking works on the full connected component of the common
patch domain containing the given arrow. -/
theorem transition_component (a : T ⟶ X) (wa : a ≫ ξ = σ) (b : T ⟶ Y) (wb : b ≫ η = σ)
    (i : Patch M u) (k : Patch M v) (he : ∀ z, u (a.an wa z) = v (b.an wb z))
    (z : σ.An s) (hi : a.an wa z ∈ i.domain) (hk : b.an wb z ∈ k.domain) :
    let C := connectedComponentIn (a.an wa ⁻¹' i.domain ∩ b.an wb ⁻¹' k.domain) z
    IsOpen C ∧ z ∈ C ∧ ∃ g : Marking M, ∀ w ∈ C,
      i.flags (a.an wa w) = move g (k.flags (b.an wb w)) := by
  have := smooth_lpc σ s
  let B := a.an wa ⁻¹' i.domain ∩ b.an wb ⁻¹' k.domain
  have ho : IsOpen B := (i.isOpen.preimage (a.continuous_an wa)).inter
    (k.isOpen.preimage (b.continuous_an wb))
  have hz : z ∈ B := ⟨hi, hk⟩
  exact ⟨ho.connectedComponentIn, mem_connectedComponentIn hz,
    transition_on a wa b wb i k ho.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hz)
      (fun _ h ↦ (connectedComponentIn_subset B z h).1)
      (fun _ h ↦ (connectedComponentIn_subset B z h).2) (fun w _ ↦ he w)⟩

end Analytic

section Atlas

variable {π : A ⟶ Sp K} {ε : E ⟶ Sp K} {σ : T ⟶ Sp K}
  {α β : E ⟶ A} {period : π.An s → Set (Fil V)}
  {j : X ⟶ A} {l : Y ⟶ A} {U : X.Opens} {W : Y.Opens}
  {N : Resolution.Model (U.ι ≫ j ≫ π)} {L : Resolution.Model (W.ι ≫ l ≫ π)}
  {q : N.Y ⟶ X} {p : L.Y ⟶ Y}

/-- The two algebraic squares suffice. No assumption on the location of the
endpoints in their exceptional fibres or on the smoothness of `T` is needed. -/
theorem atlas_period (hα : α ≫ π = ε) (hβ : β ≫ π = ε)
    (hinv : ∀ e : ε.An s, period (α.an hα e) = period (β.an hβ e))
    (hq : N.Resolves U.ι (j ≫ π) q) (hp : L.Resolves W.ι (l ≫ π) p)
    (r : T ⟶ E) (wr : r ≫ ε = σ) (a : T ⟶ N.Y) (wa : a ≫ N.π = σ)
    (b : T ⟶ L.Y) (wb : b ≫ L.π = σ)
    (ca : a ≫ q ≫ j = r ≫ α) (cb : b ≫ p ≫ l = r ≫ β) (z : σ.An s) :
    period (j.an (π' := π) rfl (q.an hq.over (a.an wa z))) =
      period (l.an (π' := π) rfl (p.an hp.over (b.an wb z))) := by
  have ea : j.an (π' := π) rfl (q.an hq.over (a.an wa z)) = α.an hα (r.an wr z) := by
    apply Subtype.ext
    change j.pt (q.pt (a.pt z.val)) = α.pt (r.pt z.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ca]
  have eb : l.an (π' := π) rfl (p.an hp.over (b.an wb z)) = β.an hβ (r.an wr z) := by
    apply Subtype.ext
    change l.pt (p.pt (b.pt z.val)) = β.pt (r.pt z.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, cb]
  rw [ea, eb, hinv]

end Atlas

section Algebraic

variable {ξ : X ⟶ Sp K} {η : Y ⟶ Sp K} {U : X.Opens} {W : Y.Opens}
  {N : Resolution.Model (U.ι ≫ ξ)} {L : Resolution.Model (W.ι ≫ η)}
  {q : N.Y ⟶ X} {p : L.Y ⟶ Y}

/-- On any open mapping into the node open the base-changed modification has
an actual section, accounting for its whole inverse image. -/
private theorem endpoint_section (hq : N.Resolves U.ι ξ q) (a : R ⟶ X) (I : R.Opens)
    (hi : I ≤ a ⁻¹ᵁ U) :
    ∃ k : I.toScheme ⟶ pullback a q, IsPullback k (𝟙 _) (pullback.fst a q) I.ι := by
  have hsub : range (I.ι ≫ a) ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hi x.property
  let t := IsOpenImmersion.lift U.ι (I.ι ≫ a) hsub
  have sq : IsPullback (t ≫ N.j) (𝟙 _) q (I.ι ≫ a) := by
    have h := (IsPullback.id_vert t).paste_horiz hq.isPullback
    rwa [show t ≫ U.ι = I.ι ≫ a from IsOpenImmersion.lift_fac ..] at h
  let k := pullback.lift I.ι (t ≫ N.j) (by rw [sq.w, Category.id_comp])
  refine ⟨k, IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_fst ..)
    (IsPullback.of_hasPullback a q).flip⟩
  rw [show k ≫ pullback.snd a q = t ≫ N.j from pullback.lift_snd ..]
  exact sq

/-- No component of the base change is supported over the complement of the
common dense open. Openness of the base change of `a` is essential here. -/
private theorem dense_endpoint (hq : N.Resolves U.ι ξ q) (a : R ⟶ X) [Etale a]
    (I : R.Opens) (hi : I ≤ a ⁻¹ᵁ U) (hd : DenseRange I.ι) :
    ∃ k : I.toScheme ⟶ pullback a q, IsPullback k (𝟙 _) (pullback.fst a q) I.ι ∧ DenseRange k := by
  obtain ⟨k, hk⟩ := endpoint_section hq a I hi
  obtain ⟨t, ht⟩ := endpoint_section hq a (a ⁻¹ᵁ U) le_rfl
  have dt : DenseRange t := by
    have e : range t = pullback.fst a q ⁻¹' range (a ⁻¹ᵁ U).ι := by
      simpa using Scheme.image_preimage_eq_of_isPullback ht.flip Set.univ
    unfold DenseRange
    rw [e, (a ⁻¹ᵁ U).range_ι]
    apply (Dense.preimage (show Dense (range N.j) from N.dense)
      (pullback.snd a q).isOpenMap).mono
    intro z hz
    change a (pullback.fst a q z) ∈ (U : Set X)
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← U.range_ι]
    exact (show pullback.snd a q z ∈ q ⁻¹' range U.ι by rw [hq.preimage]; exact hz)
  have dk : range k = pullback.fst a q ⁻¹' range I.ι := by
    simpa using Scheme.image_preimage_eq_of_isPullback hk.flip Set.univ
  refine ⟨k, hk, ?_⟩
  unfold DenseRange
  rw [dk]
  have hd' : Dense ((a ⁻¹ᵁ U).ι ⁻¹' range I.ι) := Dense.preimage hd (a ⁻¹ᵁ U).ι.isOpenMap
  apply (dt.comp (f := (Subtype.val : ↥((a ⁻¹ᵁ U).ι ⁻¹' range I.ι) → _))
    hd'.denseRange_val t.continuous).mono
  rintro _ ⟨z, rfl⟩
  change pullback.fst a q (t z.val) ∈ range I.ι
  rw [← Scheme.Hom.comp_apply, ht.w, Category.id_comp]
  exact z.property

/-- Smoothness of the common open follows from just one étale endpoint. -/
private theorem smooth_source (N : Resolution.Model (U.ι ≫ ξ)) (a : R ⟶ X) [Etale a]
    (I : R.Opens) (hi : I ≤ a ⁻¹ᵁ U) : Smooth (I.ι ≫ a ≫ ξ) := by
  have hsub : range (I.ι ≫ a) ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hi x.property
  let t := IsOpenImmersion.lift U.ι (I.ι ≫ a) hsub
  have e : t ≫ U.ι = I.ι ≫ a := IsOpenImmersion.lift_fac ..
  have : Etale (t ≫ U.ι) := by rw [e]; infer_instance
  have := Etale.of_comp t U.ι
  have : Smooth (U.ι ≫ ξ) := by rw [← N.over]; infer_instance
  rw [← Category.assoc, ← e, Category.assoc]
  infer_instance

/-- A common resolution of both endpoint pullbacks. The two maps from it to
those pullbacks are projective and surjective, and are isomorphisms over the
same dense arrow open. No functorial choice of node resolutions is used. -/
theorem common_arrow [CharZero K] (hq : N.Resolves U.ι ξ q) (hp : L.Resolves W.ι η p)
    (hu : DenseRange U.ι) (hw : DenseRange W.ι)
    (a : R ⟶ X) [Etale a] (b : R ⟶ Y) [Etale b] [IsQuasiProjective (a ≫ ξ)] :
    let I := (a ⁻¹ᵁ U) ⊓ (b ⁻¹ᵁ W)
    DenseRange I.ι ∧ ∃ (k : I.toScheme ⟶ pullback a q) (m : I.toScheme ⟶ pullback b p)
      (B : Resolution.Model (I.ι ≫ a ≫ ξ)) (x : B.Y ⟶ pullback a q) (y : B.Y ⟶ pullback b p),
      Common I.ι (a ≫ ξ) (pullback.fst a q) (pullback.fst b p) k m B x y := by
  intro I
  have hd : DenseRange I.ι := by
    unfold DenseRange at hu hw ⊢
    rw [U.range_ι] at hu
    rw [W.range_ι] at hw
    rw [I.range_ι]
    exact (hu.preimage a.isOpenMap).inter_of_isOpen_right (hw.preimage b.isOpenMap)
      (b ⁻¹ᵁ W).isOpen
  have := hq.projective
  have := hp.projective
  obtain ⟨k, hk, dk⟩ := dense_endpoint hq a I inf_le_left hd
  obtain ⟨m, hm, dm⟩ := dense_endpoint hp b I inf_le_right hd
  exact ⟨hd, k, m, common_resolution I.ι (a ≫ ξ) (smooth_source N a I inf_le_left) hd
    (pullback.fst a q) (pullback.fst b p) k m hk hm dk dm⟩

/-- The resolved arrow space dominates the original arrow space and carries
both endpoint maps. In particular the algebraic squares are conclusions. -/
theorem resolved_endpoints [CharZero K] (hq : N.Resolves U.ι ξ q) (hp : L.Resolves W.ι η p)
    (hu : DenseRange U.ι) (hw : DenseRange W.ι)
    (a : R ⟶ X) [Etale a] (b : R ⟶ Y) [Etale b] [IsQuasiProjective (a ≫ ξ)] :
    let I := (a ⁻¹ᵁ U) ⊓ (b ⁻¹ᵁ W)
    DenseRange I.ι ∧ ∃ (B : Resolution.Model (I.ι ≫ a ≫ ξ)) (d : B.Y ⟶ R)
      (u : B.Y ⟶ N.Y) (v : B.Y ⟶ L.Y), B.Resolves I.ι (a ≫ ξ) d ∧ Surjective d ∧
        u ≫ q = d ≫ a ∧ v ≫ p = d ≫ b := by
  obtain ⟨hd, _, _, B, x, y, c⟩ := common_arrow hq hp hu hw a b
  refine ⟨hd, B, _, x ≫ pullback.snd a q, y ≫ pullback.snd b p, c.base, c.onto_base, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · rw [c.comm, Category.assoc, Category.assoc, pullback.condition]

end Algebraic

section Comparison

variable {π : A ⟶ Sp K} {ε : E ⟶ Sp K} {α β : E ⟶ A}
  {period : π.An s → Set (Fil V)} {j : X ⟶ A} {l : Y ⟶ A}
  {U : X.Opens} {W : Y.Opens}
  {N : Resolution.Model (U.ι ≫ j ≫ π)} {L : Resolution.Model (W.ι ≫ l ≫ π)}
  {q : N.Y ⟶ X} {p : L.Y ⟶ Y}

/-- Arbitrary points lying over the ends of an original atlas arrow have
compatible representatives. The two points need not come from a chosen
resolution of the arrows, even over the exceptional locus. -/
theorem orbit_of_arrow (hα : α ≫ π = ε) (hβ : β ≫ π = ε)
    (hinv : ∀ e : ε.An s, period (α.an hα e) = period (β.an hβ e))
    (hq : N.Resolves U.ι (j ≫ π) q) (hp : L.Resolves W.ι (l ≫ π) p)
    (i : Patch M (period ∘ j.an (π' := π) rfl ∘ q.an hq.over))
    (k : Patch M (period ∘ l.an (π' := π) rfl ∘ p.an hp.over))
    {x : N.π.An s} {y : L.π.An s} (hx : x ∈ i.domain) (hy : y ∈ k.domain)
    (e : ε.An s) (ha : j.an (π' := π) rfl (q.an hq.over x) = α.an hα e)
    (hb : l.an (π' := π) rfl (p.an hp.over y) = β.an hβ e) :
    ∃ g : Marking M, i.flags x = move g (k.flags y) := by
  have he : M.orbit (i.flags x).fil = M.orbit (k.flags y).fil := by
    rw [i.projects x hx, k.projects y hy]
    simp only [Function.comp_apply, ha, hb, hinv]
  have h : (i.flags x).fil ∈ M.orbit (k.flags y).fil := by
    rw [← he]
    exact ⟨LinearEquiv.refl ℂ V, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨g, hg, hΛ, hgF⟩ := h
  refine ⟨⟨g, hg, hΛ⟩, VHS.Flag.ext ?_⟩
  ext n v
  obtain ⟨w, rfl⟩ := g.surjective v
  change g w ∈ (i.flags x).fil n ↔ g w ∈ ((k.flags y).fil n).map g.toLinearMap
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact hgF n w

/-- Every arrow has patches on both ends. For *any* such pair a single
marking works on the full connected component of their joint domain. -/
def Compatible (M : Model V) {ξ : X ⟶ Sp K} {η : Y ⟶ Sp K} {σ : T ⟶ Sp K}
    (f : ξ.An s → Set (Fil V)) (g : η.An s → Set (Fil V))
    (a : σ.An s → ξ.An s) (b : σ.An s → η.An s) : Prop :=
  ∀ z, (∃ (i : Patch M f) (k : Patch M g), a z ∈ i.domain ∧ b z ∈ k.domain) ∧
    ∀ (i : Patch M f) (k : Patch M g), a z ∈ i.domain → b z ∈ k.domain →
      let C := connectedComponentIn (a ⁻¹' i.domain ∩ b ⁻¹' k.domain) z
      IsOpen C ∧ z ∈ C ∧ ∃ γ : Marking M, ∀ w ∈ C, i.flags (a w) = move γ (k.flags (b w))

/-- The common smooth arrow model, the exact intersection of both analytic
finite-fibre opens upstairs, and changes of marking on the whole model. -/
def HasResolvedArrows (M : Model V) (period : π.An s → Set (Fil V))
    (hq : N.Resolves U.ι (j ≫ π) q) (hp : L.Resolves W.ι (l ≫ π) p)
    (a : R ⟶ X) (b : R ⟶ Y) : Prop :=
    let I := (a ⁻¹ᵁ U) ⊓ (b ⁻¹ᵁ W)
    DenseRange I.ι ∧ ∃ (B : Resolution.Model (I.ι ≫ a ≫ j ≫ π)) (d : B.Y ⟶ R)
      (u : B.Y ⟶ N.Y) (v : B.Y ⟶ L.Y) (hd : B.Resolves I.ι (a ≫ j ≫ π) d)
      (wu : u ≫ N.π = B.π) (wv : v ≫ L.π = B.π),
      u ≫ q = d ≫ a ∧ v ≫ p = d ≫ b ∧ Function.Surjective (d.an (s := s) hd.over) ∧
      let J := d.an hd.over ⁻¹' locus I.ι (a ≫ j ≫ π) s
      IsOpen J ∧ Dense J ∧ InjOn (d.an hd.over) J ∧
      J = (u.an wu ⁻¹' (q.an hq.over ⁻¹' locus U.ι (j ≫ π) s)) ∩
        (v.an wv ⁻¹' (p.an hp.over ⁻¹' locus W.ι (l ≫ π) s)) ∧
      Compatible M (period ∘ j.an (π' := π) rfl ∘ q.an hq.over)
        (period ∘ l.an (π' := π) rfl ∘ p.an hp.over) (u.an wu) (v.an wv)

/-- The smooth arrow space is constructed, with its analytic surjection and
the comparisons at all points. Only the original atlas needs an invariance
hypothesis. The two node opens need not have equal inverse images. -/
theorem resolved_transitions [CharZero K] [FiniteDimensional ℂ V]
    (hα : α ≫ π = ε) (hβ : β ≫ π = ε)
    (hinv : ∀ e : ε.An s, period (α.an hα e) = period (β.an hβ e))
    (hq : N.Resolves U.ι (j ≫ π) q) (hp : L.Resolves W.ι (l ≫ π) p)
    (hu : DenseRange U.ι) (hw : DenseRange W.ι)
    (hf : LocalLifts M (period ∘ j.an (π' := π) rfl ∘ q.an hq.over))
    (hg : LocalLifts M (period ∘ l.an (π' := π) rfl ∘ p.an hp.over))
    (a : R ⟶ X) [Etale a] (b : R ⟶ Y) [Etale b] [IsQuasiProjective (a ≫ j ≫ π)]
    (r : R ⟶ E) (ha : a ≫ j = r ≫ α) (hb : b ≫ l = r ≫ β) :
    HasResolvedArrows M period hq hp a b := by
  obtain ⟨hi, B, d, u, v, hd, _, cu, cv⟩ := resolved_endpoints hq hp hu hw a b
  have wr : (d ≫ r) ≫ ε = B.π := by
    rw [Category.assoc d r ε, ← hα, ← Category.assoc r α π, ← ha, Category.assoc a j π, hd.over]
  have ca : u ≫ q ≫ j = (d ≫ r) ≫ α := by
    rw [← Category.assoc u q j, cu, Category.assoc d a j, ha, Category.assoc d r α]
  have cb : v ≫ p ≫ l = (d ≫ r) ≫ β := by
    rw [← Category.assoc v p l, cv, Category.assoc d b l, hb, Category.assoc d r β]
  have wu : u ≫ N.π = B.π := by
    rw [← hq.over, ← Category.assoc u q, cu, Category.assoc d a, hd.over]
  have wv : v ≫ L.π = B.π := by
    rw [← hp.over, ← Category.assoc p l π, ← Category.assoc v (p ≫ l) π, cb,
      Category.assoc (d ≫ r) β π, hβ, wr]
  have := IsQuasiProjective.locallyOfFiniteType (a ≫ j ≫ π)
  obtain ⟨ho, _, _, hs, hinj, hden⟩ := analytic_resolution hd s hi
  refine ⟨hi, B, d, u, v, hd, wu, wv, cu, cv, hs,
    ho.preimage (d.continuous_an hd.over), hden, hinj, ?_, fun z ↦ ?_⟩
  · ext z
    change d z.val.support ∈ range (a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ W).ι ↔
      q (u z.val.support) ∈ range U.ι ∧ p (v z.val.support) ∈ range W.ι
    rw [(a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ W).range_ι, U.range_ι, W.range_ι,
      ← Scheme.Hom.comp_apply u q, ← Scheme.Hom.comp_apply v p, cu, cv]
    rfl
  obtain ⟨i, hz, _⟩ := hf.patch (u.an wu z) univ_mem
  obtain ⟨k, hz', _⟩ := hg.patch (v.an wv z) univ_mem
  exact ⟨⟨i, k, hz, hz'⟩, fun i' k' ↦ transition_component u wu v wv i' k'
    (atlas_period hα hβ hinv hq hp (d ≫ r) wr u wu v wv ca cb) z⟩

/-- Choose the node modification *before* the arrow scheme. The finite-fibre
open is the one of `isolated_node`. The choices work simultaneously for all
étale correspondences on this node mapping to the original atlas arrows. -/
theorem isolated_node_arrows [CharZero K] [FiniteDimensional ℂ V] [NoetherianSpace A]
    (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X] [LocallyOfFinitePresentation π]
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {t : P.Y ⟶ A}
    (ht : P.Resolves π.smoothLocus.ι π t) (hdim : 0 < topologicalKrullDim X)
    (hsing : topologicalKrullDim ↥((π.smoothLocus : Set A)ᶜ) ≤ 0)
    (hfin : ∀ d, (period ⁻¹' {d}).Finite) (hl : LocalLifts M (period ∘ t.an ht.over))
    (hα : α ≫ π = ε) (hβ : β ≫ π = ε)
    (hinv : ∀ e : ε.An s, period (α.an hα e) = period (β.an hβ e)) :
    ∃ (U : X.Opens) (N : Resolution.Model (U.ι ≫ j ≫ π)) (q : N.Y ⟶ X)
      (hq : N.Resolves U.ι (j ≫ π) q),
      (U : Set X) = {x | (j ≫ π).SmoothAt x ∧ j x ∈ π.smoothLocus} ∧
      DenseRange U.ι ∧ Surjective q ∧
      GenericPeriod M (period ∘ j.an (π' := π) rfl ∘ q.an hq.over)
        (q.an hq.over ⁻¹' locus U.ι (j ≫ π) s) ∧
      ∀ {R : Scheme.{0}} (a b : R ⟶ X) [Etale a] [Etale b] [IsQuasiProjective (a ≫ j ≫ π)]
        (r : R ⟶ E), a ≫ j = r ≫ α → b ≫ j = r ≫ β → HasResolvedArrows M period hq hq a b := by
  obtain ⟨U, N, q, _, hq, he, hu, hs, _, hg⟩ :=
    isolated_node j ht hdim (finite_singular_of_dim_le_zero π hsing) hfin hl
  refine ⟨U, N, q, hq, he, hu, hs, hg, ?_⟩
  intro R a b _ _ _ r ha hb
  exact resolved_transitions hα hβ hinv hq hq hu hu hg.lifts hg.lifts a b r ha hb

end Comparison
end Positive.ResolutionArrows
