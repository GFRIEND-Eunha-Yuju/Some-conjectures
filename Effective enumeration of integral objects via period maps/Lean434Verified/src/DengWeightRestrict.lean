import DengWeightMap

/-! # Restriction of the zero-weight stalk

Only the germ of the domain matters. In particular, extending a representative
arbitrarily outside a smaller neighbourhood does not assert holomorphicity there. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {Y : SchFT ℂ} {D : Set Y.X} {U W : Set Y.ratPt} {y : Y.ratPt}
  {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s t : OffOn D U → κ → ℂ}

private theorem eventually_punctOn_iff {P : OffOn D U → Prop} :
    (∀ᶠ p in punctOn D y U, P p) ↔ ∀ᶠ z in 𝓝 y, ∀ p : OffOn D U, p.val.val = z → P p := by
  rw [punctOn, punct, comap_comap, away, eventually_comap, eventually_nhdsWithin_iff]
  apply eventually_congr
  filter_upwards with z
  constructor
  · rintro hz p rfl
    exact hz p.val.property p rfl
  · exact fun hz _ ↦ hz

/-- Equality on the punctured germ also gives equality on the punctured germs
at all nearby centres, not merely the one at `y`. -/
theorem WeightNear.congr (hs : WeightNear m y s) (he : s =ᶠ[punctOn D y U] t) :
    WeightNear m y t := by
  have h := (eventually_punctOn_iff.mp he).eventually_nhds
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hs.1, ht.eventually h] with p hp hp' k
    apply (hp k).congr
    filter_upwards [(hol_val_val p).continuousAt.tendsto.eventually hp'] with q hq
    exact congrFun (hq q rfl) k
  filter_upwards [hs.2, h] with z hz hz' a
  apply (hz a).mono
  filter_upwards [eventually_punctOn_iff.mpr hz'] with p hp
  exact le_of_eq (congrArg (fun v ↦ ‖m p v‖) hp.symm)

theorem mem_weightStalk_iff : (↑s : Germ (punctOn D y U) (κ → ℂ)) ∈ weightStalk m y ↔
    WeightNear m y s := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ht.congr (Germ.coe_eq.mp he)
  · exact fun hs ↦ ⟨s, hs, rfl⟩

/-- The inclusion on the two punctured domains leaves the underlying point fixed. -/
def OffOn.incl (h : W ⊆ U) (p : OffOn D W) : OffOn D U := ⟨p.val, h p.property⟩

abbrev restrictMetric (h : W ⊆ U) (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) :=
  fun p ↦ m (OffOn.incl h p)

theorem map_punctOn_incl (D : Set Y.X) (hW : W ∈ 𝓝 y) (h : W ⊆ U) :
    Filter.map (OffOn.incl h) (punctOn D y W) = punctOn D y U := by
  have hm : Set.range (OffOn.incl (D := D) h) ∈ punctOn D y U := by
    filter_upwards [(punctOn_val D y U).eventually (punct_mem D hW)] with p hp
    exact ⟨⟨p.val, hp⟩, rfl⟩
  have he := Filter.map_comap_of_mem hm
  rw [punctOn, comap_comap] at he
  exact he

private theorem holAt_incl_iff (h : W ⊆ U) {p : OffOn D W} (hp : W ∈ 𝓝 p.val.val)
    (f : OffOn D U → ℂ) : HolAt f (OffOn.incl h p) ↔ HolAt (f ∘ OffOn.incl h) p := by
  classical
  refine ⟨fun hf ↦ hf.comp (regAt_subtype.mpr regAt_subtype_val), ?_⟩
  intro hf
  let r (q : OffOn D U) : OffOn D W := if hq : q.val.val ∈ W then ⟨q.val, hq⟩ else p
  have he : (fun q : OffOn D U ↦ q.val) =ᶠ[𝓝 (OffOn.incl h p)] fun q ↦ (r q).val := by
    filter_upwards [(hol_val_val (OffOn.incl h p)).continuousAt.tendsto.eventually hp] with q hq
    change q.val.val ∈ W at hq
    simp [r, hq]
  have hr : HolAt r (OffOn.incl h p) := regAt_subtype.mpr (regAt_subtype_val.congr he)
  have h0 : r (OffOn.incl h p) = p := Subtype.ext he.self_of_nhds.symm
  rw [← h0] at hf
  apply (hf.comp hr).congr
  filter_upwards [he] with q hq
  exact congrArg f (Subtype.ext hq.symm)

/-- Both holomorphicity and every nearby growth estimate are local in the domain. -/
theorem weightNear_restrict_iff (hW : W ∈ 𝓝 y) (h : W ⊆ U) :
    WeightNear m y s ↔ WeightNear (V := fun p ↦ V (OffOn.incl h p))
      (restrictMetric h m) y (s ∘ OffOn.incl h) := by
  have hw : ∀ᶠ z in 𝓝 y, W ∈ 𝓝 z := eventually_eventually_nhds.mpr hW
  unfold WeightNear
  refine and_congr ?_ ?_
  · rw [← map_punctOn_incl D hW h, eventually_map]
    apply eventually_congr
    filter_upwards [((punct_nhds D y).comp (punctOn_val D y W)).eventually hw] with p hp
    exact forall_congr' fun k ↦ holAt_incl_iff h (p := p) hp (fun q ↦ s q k)
  · apply eventually_congr
    filter_upwards [hw] with z hz
    exact forall_congr' fun a ↦ Slow.off_shrink_iff a hz h (fun p ↦ ‖m p (s p)‖)

theorem WeightNear.restrict (hs : WeightNear m y s) (hW : W ∈ 𝓝 y) (h : W ⊆ U) :
    WeightNear (V := fun p ↦ V (OffOn.incl h p)) (restrictMetric h m) y (s ∘ OffOn.incl h) :=
  (weightNear_restrict_iff hW h).mp hs

/-- Restriction of germs along the inclusion of a smaller neighbourhood. -/
def weightRestrict (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (hW : W ∈ 𝓝 y) (h : W ⊆ U) :
    weightStalk m y →ₗ[HolOs y]
      weightStalk (V := fun p ↦ V (OffOn.incl h p)) (restrictMetric h m) y where
  toFun g := ⟨g.val.compTendsto _ (show Tendsto (OffOn.incl h) (punctOn D y W)
      (punctOn D y U) from (map_punctOn_incl D hW h).le), by
    obtain ⟨s, hs, he⟩ := g.property
    rw [← he, Germ.coe_compTendsto]
    exact ⟨_, hs.restrict hW h, rfl⟩⟩
  map_add' := by
    rintro ⟨_, s, _, rfl⟩ ⟨_, t, _, rfl⟩
    rfl
  map_smul' := by
    rintro a ⟨_, s, _, rfl⟩
    rfl

/-- Shrinking the domain gives a canonical linear equivalence over the same local ring.
For surjectivity, any extension of the small representative suffices. -/
def weightRestrictEquiv (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (hW : W ∈ 𝓝 y) (h : W ⊆ U) :
    weightStalk m y ≃ₗ[HolOs y]
      weightStalk (V := fun p ↦ V (OffOn.incl h p)) (restrictMetric h m) y := by
  refine LinearEquiv.ofBijective (weightRestrict m hW h) ⟨?_, ?_⟩
  · rintro ⟨_, s, _, rfl⟩ ⟨_, t, _, rfl⟩ he
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [← map_punctOn_incl D hW h]
    have he' : (↑(s ∘ OffOn.incl h) : Germ (punctOn D y W) (κ → ℂ)) = ↑(t ∘ OffOn.incl h) :=
      congrArg Subtype.val he
    have hst := Germ.coe_eq.mp he'
    exact hst
  · rintro ⟨_, t, ht, rfl⟩
    have hinj : Function.Injective (OffOn.incl (D := D) h) :=
      fun _ _ he ↦ Subtype.ext (congrArg (fun p : OffOn D U ↦ p.val) he)
    obtain ⟨s, rfl⟩ := hinj.surjective_comp_right' (0 : OffOn D U → κ → ℂ) t
    exact ⟨⟨↑s, s, (weightNear_restrict_iff hW h).mpr ht, rfl⟩, rfl⟩

/-- The image of a representative is its literal restriction, with no choice of extension. -/
theorem weightRestrictEquiv_mk (hW : W ∈ 𝓝 y) (h : W ⊆ U) (hs : WeightNear m y s) :
    weightRestrictEquiv m hW h ⟨↑s, s, hs, rfl⟩ =
      ⟨↑(s ∘ OffOn.incl h), _, hs.restrict hW h, rfl⟩ := rfl

theorem weightRestrictEquiv_apply (hW : W ∈ 𝓝 y) (h : W ⊆ U) (g : weightStalk m y) :
    (weightRestrictEquiv m hW h g).val =
      g.val.compTendsto (OffOn.incl h) (lc := punctOn D y W) (map_punctOn_incl D hW h).le := rfl

@[simp] theorem weightRestrictEquiv_refl (hU : U ∈ 𝓝 y) :
    weightRestrictEquiv m hU (Set.Subset.refl U) = LinearEquiv.refl (HolOs y) (weightStalk m y) := by
  apply LinearEquiv.ext
  rintro ⟨_, s, _, rfl⟩
  rfl

/-- Successive restrictions agree with direct restriction. -/
theorem weightRestrictEquiv_trans {T : Set Y.ratPt} (hW : W ∈ 𝓝 y) (h : W ⊆ U)
    (hT : T ∈ 𝓝 y) (i : T ⊆ W) :
    (weightRestrictEquiv m hW h).trans (weightRestrictEquiv (restrictMetric h m) hT i) =
      weightRestrictEquiv m hT (i.trans h) := by
  apply LinearEquiv.ext
  rintro ⟨_, s, _, rfl⟩
  rfl

/-- Frame expansion commutes with restriction without changing the scalar germs. -/
theorem weightRestrictEquiv_weightMap {ι : Type*} [Fintype ι] {v : ι → OffOn D U → κ → ℂ}
    (hW : W ∈ 𝓝 y) (h : W ⊆ U) (hv : ∀ i, WeightNear m y (v i)) (u : ι → HolOs y) :
    weightRestrictEquiv m hW h (weightMap hv u) =
      weightMap (fun i ↦ (hv i).restrict hW h) u := by
  apply Subtype.ext
  rw [weightRestrictEquiv_apply, weightMap_apply, weightMap_apply]
  rfl

#print axioms WeightNear.congr
#print axioms weightNear_restrict_iff
#print axioms weightRestrictEquiv
#print axioms weightRestrictEquiv_mk
#print axioms weightRestrictEquiv_refl
#print axioms weightRestrictEquiv_trans
#print axioms weightRestrictEquiv_weightMap
end Positive.Active.Deng
end
