import GenusBoundary40
import GenusCrossing40

/-! # Removing omitted axes in singular markings

A full-boundary adapted frame extends as a regular frame on the complement
of the selected boundary. Neither a positive limit of its length nor a smooth
extension is required. Its length on the dense complement is prescribed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.MetricCocycle
open private lift_at near_punct val_unique from GenusBoundary40
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt}
    {K : HolLine (Off D)} {T : HolLine (Off E)} {w : Off D → ℝ}
    {v : Off E → ℝ} {g : Off E → ℂ}

/-- At an omitted point the adapted frame and a regular comparison frame have
mutually inverse holomorphic transition functions. Hence the length has an
actual positive limit there, even for a singular metric along the active part. -/
theorem adapted_limit (hE : SNC Y.π E) (hD : SNC Y.π D) (i : D ⊆ E)
    (hw : ∀ p, 0 < w p) (hv : ∀ q, 0 < v q) (hr : RegularWeight K w)
    (j : FramePull (forgetOff i) K T g) (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q)
    {t : (HolSheaf (Off E)).Rawˣ} (ho : IsOpen U)
    (ht : ∀ q : Off E, q.val ∈ U → T.RegAt q t) (ha : Adapted E U (length v t))
    (p : Off D) (hp : p.val ∈ U) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (length v t) (punct E p.val) (𝓝 c) := by
  obtain ⟨s,hs⟩ := K.exists_frame p
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hs.eventually
  obtain ⟨A,hA,eA⟩ := isOpen_induced_iff.mp hVo
  let W := A ∩ {y : Y.ratPt | y.val.support ∉ D}
  have hW : IsOpen W := hA.inter (hD.isClosed.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val))
  have hpW : p.val ∈ W := ⟨show p ∈ Subtype.val ⁻¹' A by rwa [eA],p.property⟩
  have hreg (x : Off D) (hx : x.val ∈ W) : K.RegAt x s := by
    apply hV
    rw [← eA]; exact hx.1
  obtain ⟨b,hb⟩ := j s
  have br (q : Off E) (hq : q.val ∈ W) : T.RegAt q b := (hb q).1 (hreg _ hq)
  have bl : length v b = length w s ∘ forgetOff i := by
    funext q
    simp only [Function.comp_apply,length,(hb q).2,norm_mul,e]; ring
  have pos (x : Off D) : 0 < length w s x := mul_pos (norm_pos_iff.mpr (vals_ne s x)) (hw x)
  have ba : Adapted E W (length v b) := by
    rw [bl]
    exact Adapted.extra i hE hD pos (fun x hx ↦ hr s x (hreg x hx)) (fun _ hy hd ↦ (hy.2 hd).elim)
  obtain ⟨f,hf,ef⟩ := ExtendCocycle.extend hE (ho.inter hW)
    (fun q hq ↦ holAt_ratio (ht q hq.1) (br q hq.2))
    (belowPole_ratio hE.isClosed T hv ht br ha ba)
  obtain ⟨d,hd,ed⟩ := ExtendCocycle.extend hE (hW.inter ho)
    (fun q hq ↦ holAt_ratio (br q hq.1) (ht q hq.2))
    (belowPole_ratio hE.isClosed T hv br ht ba ha)
  have inv : f p.val * d p.val = 1 := by
    have he : Set.EqOn (fun y ↦ f y * d y) (fun _ ↦ 1) (U ∩ W) := by
      refine ExtendCocycle.equality hE (ho.inter hW)
        (fun y hy ↦ (hf y hy).continuousAt.mul (hd y ⟨hy.2,hy.1⟩).continuousAt)
        (fun _ _ ↦ continuousAt_const) ?_
      intro q hq
      rw [ef q hq,ed q ⟨hq.2,hq.1⟩,Pi.div_apply,Pi.div_apply]
      rw [div_mul_div_cancel₀ (vals_ne b q),div_self (vals_ne t q)]
    exact he ⟨hp,hpW⟩
  have fp : 0 < ‖f p.val‖ := norm_pos_iff.mpr (left_ne_zero_of_mul (inv ▸ one_ne_zero))
  have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
    tendsto_subtype_rng.mpr (punct_nhds E p.val)
  refine ⟨_,mul_pos fp (pos p),?_⟩
  apply (((hf _ ⟨hp,hpW⟩).continuousAt.tendsto.norm.comp (punct_nhds E p.val)).mul
    ((hr s p hs).tendsto.comp hi)).congr'
  filter_upwards [punct_mem E ((ho.inter hW).mem_nhds ⟨hp,hpW⟩)] with q hq
  change ‖f q.val‖ * (length w s ∘ forgetOff i) q = length v t q
  rw [ef q hq,← bl,Pi.div_apply,norm_div,length,length,← mul_assoc,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (vals_ne b q))]

/-- The extended unit has precisely the same phase on the dense open. -/
theorem lift_adapted_frame (hE : SNC Y.π E) (hD : SNC Y.π D) (i : D ⊆ E)
    (hw : ∀ p, 0 < w p) (hv : ∀ q, 0 < v q) (hr : RegularWeight K w)
    (j : FramePull (forgetOff i) K T g) (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q)
    {t : (HolSheaf (Off E)).Rawˣ} (ho : IsOpen U)
    (ht : ∀ q : Off E, q.val ∈ U → T.RegAt q t) (ha : Adapted E U (length v t)) :
    ∃ u : (HolSheaf (Off D)).Rawˣ, (∀ p : Off D, p.val ∈ U → K.RegAt p u) ∧
      ∀ q : Off E, q.val ∈ U → g q * vals u.val (forgetOff i q) = vals t.val q := by
  have h (p : Off D) : ∃ s : (HolSheaf (Off D)).Rawˣ, p.val ∈ U → K.RegAt p s ∧
      ∀ᶠ q in punct E p.val, g q * vals s.val (forgetOff i q) = vals t.val q := by
    by_cases hp : p.val ∈ U
    · obtain ⟨c,hc,hl⟩ := adapted_limit hE hD i hw hv hr j e ho ht ha p hp
      obtain ⟨u,hu⟩ := lift_at hE i hw hr j e p ((punct_mem E (ho.mem_nhds hp)).mono ht) hc hl
      exact ⟨u,fun _ ↦ hu⟩
    · exact ⟨1,fun h ↦ (hp h).elim⟩
  choose s hs using h
  let b : (HolSheaf (Off D)).Raw := fun p ↦ (s p).val p
  let u := LineBundle.unitize b
  have eu (p : Off D) : u.val p = (s p).val p :=
    LineBundle.unitize_apply (vals_isUnit.mp (vals_ne (s p) p))
  have ng (q : Off E) : g q ≠ 0 := norm_ne_zero_iff.mp (left_ne_zero_of_mul
    (by rw [← e q]; exact (hw _).ne'))
  refine ⟨u,fun p hp ↦ (hs p hp).1.congr ?_,?_⟩
  · filter_upwards [(ho.preimage continuous_subtype_val).eventually_mem hp,
      (hs p hp).1.eventually,near_punct (hs p hp).2] with q hq hq' he
    refine (unique_vals hq' (hs q hq).1 ?_).trans (eu q).symm
    filter_upwards [hq'.eventually,(hs q hq).1.eventually,near_punct he,
      near_punct (hs q hq).2] with x hx hx' h₁ h₂
    apply val_unique hE i hx hx'
    filter_upwards [h₁,h₂] with z hz hz' using mul_left_cancel₀ (ng z) (hz.trans hz'.symm)
  · intro q hq
    have he := (hs (forgetOff i q) hq).2
    rw [punct,away,eventually_comap,eventually_nhdsWithin_iff] at he
    have eq : vals u.val (forgetOff i q) = vals (s (forgetOff i q)).val (forgetOff i q) :=
      congrArg (fun z ↦ HolRing.value z) (eu _)
    rw [eq]; exact he.self_of_nhds q.property q rfl

variable {A : Y.X.Line} {f : Off E → ℂ}

/-- Inverse to the phase calculation in `Presents.enlarge`. The extension
keeps the same algebraic line and comparison function, up to the given change
of frame. Its metric estimate is at this stage still on the full boundary. -/
theorem Presents.remove_omitted (hE : SNC Y.π E) (hD : SNC Y.π D) (i : D ⊆ E)
    (hw : ∀ p, 0 < w p) (hv : ∀ q, 0 < v q) (hr : RegularWeight K w)
    (j : FramePull (forgetOff i) K T g) (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q)
    (H : Presents E T A f (fun U t ↦ Adapted E U (length v t))) :
    ∃ k, g * (k ∘ forgetOff i) = f ∧
      Presents D K A k (fun U u ↦ Adapted E U (length w u ∘ forgetOff i)) := by
  have fnz := H.ne
  choose V a t ho hx ha ht hb using H
  choose u hu eu using fun y ↦ lift_adapted_frame hE hD i hw hv hr j e (ho y)
    (fun q hq ↦ (ht y q hq).1) (hb y)
  have ng (q : Off E) : g q ≠ 0 := norm_ne_zero_iff.mp (left_ne_zero_of_mul
    (by rw [← e q]; exact (hw _).ne'))
  have cmp (y : Y.ratPt) (q : Off E) (hq : q.val ∈ V y) :
      g q * vals (u y).val (forgetOff i q) = f q * vals (a y).val q.val :=
    (eu y q hq).trans (ht y q hq).2
  have eq (y z : Y.ratPt) (p : Off D) (hy : p.val ∈ V y) (hz : p.val ∈ V z) :
      vals (a y).val p.val / vals (a z).val p.val = vals (u y).val p / vals (u z).val p := by
    have hne := punctOn_neBot hE.isClosed hE.isCartier isOpen_univ (Set.mem_univ p.val)
    have := (punctOn_val E p.val Set.univ).neBot
    have hi : Tendsto (forgetOff i) (punct E p.val) (𝓝 p) :=
      tendsto_subtype_rng.mpr (punct_nhds E p.val)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((holAt_ratio (ha y _ hy) (ha z _ hz)).continuousAt.tendsto.comp (punct_nhds E p.val))
      ((holAt_ratio (hu y p hy) (hu z p hz)).continuousAt.tendsto.comp hi)
    filter_upwards [punct_mem E ((ho y).mem_nhds hy),punct_mem E ((ho z).mem_nhds hz)] with q hq hq'
    simp only [Function.comp_apply,Pi.div_apply]
    symm; rw [← mul_div_mul_left _ _ (ng q),cmp y q hq,cmp z q hq',mul_div_mul_left _ _ (fnz q)]
  obtain ⟨s,_,hs⟩ := match_frames (restrictLine D (Y.holLine cxPt A)) K
    (fun y ↦ Subtype.val ⁻¹' V y) (fun y ↦ (ho y).preimage continuous_subtype_val)
    (fun p ↦ ⟨p.val,hx p.val⟩) (fun y ↦ restrictUnit D (a y)) u
    (fun y p hp ↦ (HolSheaf.map (offIncl D) (fun _ ↦ regAt_subtype_val)).regAt_lineMap
      (x := p) (ha y p.val hp)) hu (fun y z p hy hz ↦ by rw [vals_restrict,vals_restrict]; exact eq y z p hy hz)
  have c (y : Y.ratPt) (p : Off D) (hp : p.val ∈ V y) :
      vals (u y).val p = vals s.val p * vals (a y).val p.val := by
    simpa only [vals_restrict] using (hs y p hp).symm
  refine ⟨vals s.val,?_,fun y ↦ ⟨V y,a y,u y,ho y,hx y,ha y,
    fun p hp ↦ ⟨hu y p hp,c y p hp⟩,?_⟩⟩
  · funext q
    have he := cmp q.val q (hx q.val)
    rw [c q.val (forgetOff i q) (hx q.val),← mul_assoc] at he
    exact mul_right_cancel₀ (vals_ne _ _) he
  · intro x h₁ h₂ b
    have hl : length w (u y) ∘ forgetOff i =ᶠ[punct E x] length v (t y) := by
      filter_upwards [punct_mem E ((ho y).mem_nhds h₁)] with q hq
      simp only [Function.comp_apply,length,← eu y q hq,e,norm_mul]; ring
    obtain ⟨hslow,α,B,hα,hB,hbound⟩ := hb y x h₁ h₂ b
    refine ⟨?_,α,B,hα,hB,?_⟩
    · intro δ hδ
      obtain ⟨C,hC,hc⟩ := hslow δ hδ
      refine ⟨C,hC,?_⟩
      filter_upwards [hl,hc] with q he hq using he.trans_le hq
    · filter_upwards [hl,hbound] with q he hq using (congrArg Inv.inv he).trans_le hq

end Positive.Active.Deng.MetricCocycle
end
