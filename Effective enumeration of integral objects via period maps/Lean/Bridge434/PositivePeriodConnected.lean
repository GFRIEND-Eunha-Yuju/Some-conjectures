import PositivePeriodGerm

open Q478.Hodge Filter Topology
namespace Positive
noncomputable section
set_option maxHeartbeats 3500000

variable {G D E M X I R : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace X] [TopologicalSpace R]
  {U : I → Set X} {f : I → X → D} {s t : R → X}

theorem period_connected_edge (hf : ∀ i, chartContinuation G ((U i).restrict (f i)))
    (ho : ∀ i, IsOpen (U i)) (hs : Continuous s) (ht : Continuous t)
    (os : IsOpenMap s) (ot : IsOpenMap t)
    {i j : I} {r : R} (hi : s r ∈ U i) (hj : t r ∈ U j)
    {g : G} (hg : ∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) :
    ∃ e : centralSpace ℝ E (chartFixers G ((U i).restrict (f i))) ≃ₗ[ℝ]
        centralSpace ℝ E (chartFixers G ((U j).restrict (f j))),
      ∀ T, (e T).val = conjugateLinear g T.val := by
  have hsi : ∀ᶠ y in 𝓝 r, s y ∈ U i := ((ho i).preimage hs).mem_nhds hi
  have htj : ∀ᶠ y in 𝓝 r, t y ∈ U j := ((ho j).preimage ht).mem_nhds hj
  obtain ⟨V,hV,hopen,hr⟩ := mem_nhds_iff.mp (hg.and (hsi.and htj))
  have forward : ∀ k ∈ chartFixers G ((U j).restrict (f j)),
      g⁻¹ * k * g ∈ chartFixers G ((U i).restrict (f i)) := by
    intro k hk
    apply hf i _ (Subtype.val ⁻¹' (s '' V)) ((os V hopen).preimage continuous_subtype_val)
      ⟨⟨s r, hi⟩, r, hr, rfl⟩
    rintro ⟨x,hx⟩ ⟨y,hy,eq⟩
    change s y = x at eq
    have hk' : k • f j (t y) = f j (t y) := hk ⟨t y, (hV hy).2.2⟩
    change (g⁻¹ * k * g) • f i x = f i x
    rw [← eq, mul_smul, mul_smul, (hV hy).1, hk', ← (hV hy).1, inv_smul_smul]
  have back : ∀ k ∈ chartFixers G ((U i).restrict (f i)),
      g * k * g⁻¹ ∈ chartFixers G ((U j).restrict (f j)) := by
    intro k hk
    apply hf j _ (Subtype.val ⁻¹' (t '' V)) ((ot V hopen).preimage continuous_subtype_val)
      ⟨⟨t r, hj⟩, r, hr, rfl⟩
    rintro ⟨x,hx⟩ ⟨y,hy,eq⟩
    change t y = x at eq
    have hk' : k • f i (s y) = f i (s y) := hk ⟨s y, (hV hy).2.1⟩
    change (g * k * g⁻¹) • f j x = f j x
    rw [← eq, mul_smul, mul_smul, ← (hV hy).1, inv_smul_smul, hk']
  refine ⟨{
    toEquiv := linearCentralTransport (R := ℝ) (V := E) g forward back
    map_add' := ?_
    map_smul' := ?_ }, fun _ => rfl⟩
  · intro S T
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • (S.val (g⁻¹ • x) + T.val (g⁻¹ • x)) =
      g • S.val (g⁻¹ • x) + g • T.val (g⁻¹ • x)
    exact smul_add _ _ _
  · intro c T
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g • (c • T.val (g⁻¹ • x)) = c • (g • T.val (g⁻¹ • x))
    exact smul_comm _ _ _

theorem period_connected_coord (hf : ∀ i, chartContinuation G ((U i).restrict (f i)))
    (ho : ∀ i, IsOpen (U i)) (hs : Continuous s) (ht : Continuous t)
    (os : IsOpenMap s) (ot : IsOpenMap t)
    (hg : ∀ i j r, s r ∈ U i → t r ∈ U j →
      ∃ g : G, ∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y))
    (i₀ : I) (hc : ∀ i, Relation.EqvGen (fun a b => ∃ r, s r ∈ U a ∧ t r ∈ U b) i₀ i) :
    Nonempty (PeriodCoord G E (centralSpace ℝ E (chartFixers G ((U i₀).restrict (f i₀)))) U f) := by
  have he : ∀ a b, Relation.EqvGen (fun i j => ∃ r, s r ∈ U i ∧ t r ∈ U j) a b →
      Nonempty (centralSpace ℝ E (chartFixers G ((U a).restrict (f a))) ≃ₗ[ℝ]
        centralSpace ℝ E (chartFixers G ((U b).restrict (f b)))) := by
    intro a b hab
    induction hab with
    | rel i j h =>
      obtain ⟨r, hi, hj⟩ := h
      obtain ⟨g, hgr⟩ := hg i j r hi hj
      obtain ⟨e, _⟩ := period_connected_edge (E := E) hf ho hs ht os ot hi hj hgr
      exact ⟨e⟩
    | refl i => exact ⟨LinearEquiv.refl ℝ _⟩
    | symm _ _ _ ih => exact ⟨(Classical.choice ih).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨(Classical.choice ih₁).trans (Classical.choice ih₂)⟩
  exact ⟨fun i => Classical.choice (he i₀ i (hc i))⟩

theorem period_connected_germ (B : PeriodCoord G E M U f)
    (hf : ∀ i, chartContinuation G ((U i).restrict (f i)))
    (ho : ∀ i, IsOpen (U i)) (hs : Continuous s) (ht : Continuous t)
    (os : IsOpenMap s) (ot : IsOpenMap t)
    {i j : I} {r : R} (hi : s r ∈ U i) (hj : t r ∈ U j)
    (hg : ∃ g : G, ∀ᶠ y in 𝓝 r, g • f i (s y) = f j (t y)) :
    ∃ A, periodGerm B i j s t r A := by
  obtain ⟨g, hgr⟩ := hg
  obtain ⟨e, he⟩ := period_connected_edge (E := E) hf ho hs ht os ot hi hj hgr
  refine ⟨((B i).trans e).trans (B j).symm, g, hgr, ?_⟩
  intro v
  change (B j ((B j).symm (e (B i v)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  exact he (B i v)

end
end Positive

#print axioms Positive.period_connected_coord
#print axioms Positive.period_connected_germ
