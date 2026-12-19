import DengFilteredTransport

/-! # Operators on zero-weight filtered readings

The two systems may have different chart indices, storage spaces and metric
spaces. Control of an operator on `valueSpace` suffices. For composition we
retain the uniform estimate only on values of actual local lifts: preservation
of lifts need not imply preservation of the entire pointwise constraint space.
All growth tests below concern operators, not zero-weight sections.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {ι κ τ E F G H K P : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    {C : FilteredReadings D U ι E H} {C' : FilteredReadings D U κ F K}
    {C'' : FilteredReadings D U τ G P}
    {A A' : OffOn D U → E →ₗ[ℂ] F} {B : OffOn D U → F →ₗ[ℂ] G} {s : OffOn D U → E}

/-- The coefficient of an action near one centre. Neither the lift nor the
estimate presupposes that the input has weight zero. -/
structure ActionNear (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (y : Y.ratPt) (A : OffOn D U → E →ₗ[ℂ] F) : Prop where
  lift : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p
  growth : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z, ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ p in punctOn D z U, ∀ s, C.LiftAt s p →
      ‖C'.metric p (A p (s p))‖ ≤ M * a.radius p.val.val ^ (-ε) * ‖C.metric p (s p)‖

private theorem punct_near {R : OffOn D U → Prop} (h : ∀ᶠ p in punctOn D y U, R p) :
    ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, R p := by
  simp only [punctOn, punct, comap_comap, away, eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

namespace ActionNear

/-- A scalar upper bound on the relative operator norm on `valueSpace`.
In particular this works for degenerate metric maps, without dividing by a norm. -/
theorem of_slow {b : OffOn D U → ℝ}
    (hl : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (hb : ∀ᶠ p in punctOn D y U, ∀ v ∈ C.valueSpace p,
      ‖C'.metric p (A p v)‖ ≤ b p * ‖C.metric p v‖)
    (hs : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z,
      Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) b) : ActionNear C C' y A := by
  refine ⟨hl, ?_⟩
  filter_upwards [punct_near hb, hs] with z hz ha a ε hε
  obtain ⟨M,hM,h⟩ := ha a ε hε
  refine ⟨M,hM,?_⟩
  filter_upwards [hz,h] with p hp hm s hsp
  exact (hp _ hsp.mem_valueSpace).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

/-- A single equation and sufficiently small positive exponents at each
nearby centre suffice. The equation and cutoff may vary with the centre. -/
theorem of_small (hD : IsClosed D) {b : OffOn D U → ℝ}
    (hl : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (hb : ∀ᶠ p in punctOn D y U, ∀ v ∈ C.valueSpace p,
      ‖C'.metric p (A p v)‖ ≤ b p * ‖C.metric p v‖)
    (hs : ∀ᶠ z in 𝓝 y, ∃ (a : Equation D z) (η : ℝ), 0 < η ∧
      ∀ δ : ℝ, 0 < δ → δ < η → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ p in punctOn D z U, b p ≤ M * a.radius p.val.val ^ (-δ)) : ActionNear C C' y A := by
  refine of_slow hl hb ?_
  filter_upwards [hs] with z hz a'
  obtain ⟨a,η,hη,h⟩ := hz
  exact (Slow.offOn_equation_iff hD a a' b).mp (Slow.offOn_of_small hD a hη h)

/-- A locally bounded relative norm needs no further growth input, even
when the storage-space metric is not continuous. -/
theorem of_bounded (hD : IsClosed D) {M : ℝ}
    (hl : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (hb : ∀ᶠ p in punctOn D y U, ∀ v ∈ C.valueSpace p,
      ‖C'.metric p (A p v)‖ ≤ M * ‖C.metric p v‖) : ActionNear C C' y A := by
  refine of_slow (b := fun _ ↦ M) hl hb ?_
  filter_upwards with z a ε hε
  have ht := (punct_nhds D z).comp (punctOn_val D z U)
  have ha : Tendsto (fun p : OffOn D U ↦ a.radius p.val.val ^ ε) (punctOn D z U)
      (𝓝 (a.radius z ^ ε)) :=
    (a.holAt_evalFn.continuousAt.norm.rpow_const (Or.inr hε.le)).tendsto.comp ht
  have h0 : 0 ≤ a.radius z ^ ε := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨(|M| + 1) * (a.radius z ^ ε + 1), by positivity, ?_⟩
  filter_upwards [ha.eventually_lt_const (lt_add_one _),
    ((punct_val D z).comp (punctOn_val D z U)).eventually (a.pos hD)] with p h hp
  change 0 < a.radius p.val.val at hp
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact mul_le_mul ((le_abs_self M).trans (lt_add_one _).le) h.le
    (Real.rpow_nonneg hp.le _) (by positivity)

/-- It suffices to intertwine the metrics for vectors in the moving value space. -/
theorem of_opNorm (T : OffOn D U → H →L[ℂ] K)
    (hl : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (he : ∀ᶠ p in punctOn D y U, ∀ v ∈ C.valueSpace p, C'.metric p (A p v) = T p (C.metric p v))
    (ht : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z,
      Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖T p‖)) :
    ActionNear C C' y A := by
  refine of_slow hl ?_ ht
  filter_upwards [he] with p hp v hv
  rw [hp v hv]
  exact (T p).le_opNorm _

/-- No extension of a metric operator from the metric image of `valueSpace`
to all of `H` is necessary. Only the restricted norm is tested. -/
theorem of_valueOpNorm (T : (p : OffOn D U) → ↥((C.valueSpace p).map (C.metric p)) →L[ℂ] K)
    (hl : ∀ᶠ p in punctOn D y U, ∀ s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (he : ∀ᶠ p in punctOn D y U, ∀ v, ∀ hv : v ∈ C.valueSpace p,
      C'.metric p (A p v) = T p ⟨C.metric p v, v, hv, rfl⟩)
    (ht : ∀ᶠ z in 𝓝 y, ∀ a : Equation D z,
      Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖T p‖)) :
    ActionNear C C' y A := by
  refine of_slow hl ?_ ht
  filter_upwards [he] with p hp v hv
  rw [hp v hv]
  exact (T p).le_opNorm _

theorem eventually (hA : ActionNear C C' y A) : ∀ᶠ z in 𝓝 y, ActionNear C C' z A := by
  filter_upwards [punct_near hA.lift, eventually_eventually_nhds.mpr hA.growth] with z hl hg
  exact ⟨hl,hg⟩

private theorem half_estimate {r ε M N u v w : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hM : 0 < M)
    (hw : w ≤ M * r ^ (-(ε / 2)) * v) (hv : v ≤ N * r ^ (-(ε / 2)) * u) :
    w ≤ M * N * r ^ (-ε) * u := by
  have he : -(ε / 2) + -(ε / 2) = -ε := by ring
  have hn : -(ε / 2) + -(ε / 2) ≠ 0 := he ▸ neg_ne_zero.mpr hε.ne'
  refine (hw.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_
  rw [← mul_assoc, mul_mul_mul_comm M _ N _, ← Real.rpow_add' hr hn, he]

/-- Split an arbitrary positive exponent between the operator and the source.
Nearby centres use the same representative. -/
theorem weight (hA : ActionNear C C' y A) (hs : C.Weight s y) :
    C'.Weight (fun p ↦ A p (s p)) y := by
  constructor
  · filter_upwards [hA.lift,hs.1] with p hp hv using hp _ hv
  filter_upwards [hA.growth,hs.2,punct_near hs.1] with z hg hz hl a ε hε
  obtain ⟨M,hM,h⟩ := hg a (ε / 2) (half_pos hε)
  obtain ⟨N,hN,h'⟩ := hz a (ε / 2) (half_pos hε)
  refine ⟨M * N,mul_pos hM hN,?_⟩
  filter_upwards [h,h',hl] with p hp hp' hv
  simpa only [mul_one] using half_estimate (u := 1) (N := N) (r := a.radius p.val.val)
    (norm_nonneg _) hε hM (hp _ hv) (by simpa only [mul_one] using hp')

/-- The intermediate value comes with a lift. No assumption that `A` maps all
of `C.valueSpace` into `C'.valueSpace` is made. -/
theorem comp (hB : ActionNear C' C'' y B) (hA : ActionNear C C' y A) :
    ActionNear C C'' y (fun p ↦ (B p).comp (A p)) := by
  constructor
  · filter_upwards [hA.lift,hB.lift] with p ha hb s hs using hb _ (ha s hs)
  filter_upwards [hA.growth,hB.growth,punct_near hA.lift] with z ha hb hl a ε hε
  obtain ⟨M,hM,h⟩ := hb a (ε / 2) (half_pos hε)
  obtain ⟨N,hN,h'⟩ := ha a (ε / 2) (half_pos hε)
  refine ⟨M * N,mul_pos hM hN,?_⟩
  filter_upwards [h,h',hl] with p hp hp' hv s hs
  exact half_estimate (r := a.radius p.val.val) (norm_nonneg _) hε hM (hp _ (hv _ hs)) (hp' _ hs)

/-- Restrict pointwise evaluation on punctured germs to an actual linear map
over the full local analytic ring. -/
def stalkMap (hA : ActionNear C C' y A) : C.stalk y →ₗ[HolOs y] C'.stalk y where
  toFun g := ⟨Germ.map₂ (fun (f : E →ₗ[ℂ] F) v ↦ f v) ↑A g.val, by
    obtain ⟨v,hv,he⟩ := g.property
    rw [← he, Germ.map₂_coe]
    exact mem_stalk_iff.mpr (hA.weight hv)⟩
  map_add' := by
    rintro ⟨_,v,hv,rfl⟩ ⟨_,w,hw,rfl⟩
    apply Subtype.ext
    change (↑(fun p ↦ A p (v p + w p)) : Germ (punctOn D y U) F) =
      ↑(fun p ↦ A p (v p) + A p (w p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦ map_add (A p) _ _)
  map_smul' := by
    rintro a ⟨_,v,hv,rfl⟩
    apply Subtype.ext
    change (↑(fun p ↦ A p (a.rep p.val.val • v p)) : Germ (punctOn D y U) F) =
      ↑(fun p ↦ a.rep p.val.val • A p (v p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦ map_smul (A p) _ _)

theorem stalkMap_val (hA : ActionNear C C' y A) (g : C.stalk y) :
    (hA.stalkMap g).val = Germ.map₂ (fun (f : E →ₗ[ℂ] F) v ↦ f v) ↑A g.val := rfl

theorem stalkMap_rep (hA : ActionNear C C' y A) {g : C.stalk y}
    (he : (↑s : Germ (punctOn D y U) E) = g.val) :
    (hA.stalkMap g).val = ↑(fun p ↦ A p (s p)) := by
  rw [stalkMap_val, ← he, Germ.map₂_coe]

theorem stalkMap_congr (hA : ActionNear C C' y A) (hA' : ActionNear C C' y A')
    (he : ∀ᶠ p in punctOn D y U, ∀ v ∈ C.valueSpace p, A p v = A' p v) :
    hA.stalkMap = hA'.stalkMap := by
  refine LinearMap.ext fun g ↦ Subtype.ext ?_
  obtain ⟨v,hv,h⟩ := g.property
  rw [hA.stalkMap_rep h, hA'.stalkMap_rep h]
  apply Germ.coe_eq.mpr
  filter_upwards [he,hv.1] with p hp hl using hp _ hl.mem_valueSpace

theorem stalkMap_comp (hB : ActionNear C' C'' y B) (hA : ActionNear C C' y A) :
    (hB.comp hA).stalkMap = hB.stalkMap.comp hA.stalkMap := by
  refine LinearMap.ext fun g ↦ Subtype.ext ?_
  obtain ⟨v,_,h⟩ := g.property
  exact ((hB.comp hA).stalkMap_rep h).trans (hB.stalkMap_rep (hA.stalkMap_rep h).symm).symm

/-- A total family representing the local morphism. No regularity is asserted
outside the open locus of `ActionNear`. -/
def localMap (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (A : OffOn D U → E →ₗ[ℂ] F) (z : Y.ratPt) : C.stalk z →ₗ[HolOs z] C'.stalk z := by
  classical
  exact if h : ActionNear C C' z A then h.stalkMap else 0

theorem localMap_eq (hA : ActionNear C C' y A) : localMap C C' A y = hA.stalkMap := by
  simp only [localMap, dite_eq_left hA]

/-- A single local estimate gives a morphism on a neighbourhood, not just
one homomorphism between the two stalks at the centre. -/
theorem homRegAt (hA : ActionNear C C' y A) :
    C.toMod.HomRegAt C'.toMod y (localMap C C' A) := by
  filter_upwards [hA.eventually] with z hz t ht
  obtain ⟨v,hv⟩ := C.regAt_iff.mp ht
  refine C'.regAt_iff.mpr ⟨fun p ↦ A p (v p), ?_⟩
  filter_upwards [hz.eventually,hv] with w hw he
  rw [hw.localMap_eq]
  exact (hw.stalkMap_rep he).symm

end ActionNear

/-- Evaluate a stalk over a point of the punctured domain. This is not an
evaluation of a boundary stalk or a choice of an extension of a representative. -/
def offValue (C : FilteredReadings D U ι E H) (p : OffOn D U) (g : C.stalk p.val.val) : E :=
  Germ.liftOn g.val (fun f ↦ f p) (by
    intro f g he
    rw [punctOn_eq_nhds_off] at he
    exact he.self_of_nhds)

theorem offValue_rep (C : FilteredReadings D U ι E H) (p : OffOn D U) {g : C.stalk p.val.val}
    (he : (↑s : Germ (punctOn D p.val.val U) E) = g.val) : C.offValue p g = s p := by
  unfold offValue
  rw [← he]
  rfl

theorem offValue_mem (C : FilteredReadings D U ι E H) (p : OffOn D U) (g : C.stalk p.val.val) :
    C.offValue p g ∈ C.valueSpace p := by
  obtain ⟨v,hv,he⟩ := g.property
  rw [C.offValue_rep p he]
  have hl := hv.1
  rw [punctOn_eq_nhds_off] at hl
  exact hl.self_of_nhds.mem_valueSpace

/-- A morphism germ is determined by ordinary values in a punctured
neighbourhood. The conclusion compares the maps on a full neighbourhood,
not just on the single stalk at `y`. -/
theorem homRegAt_ext_off {f g : ∀ z, C.stalk z →ₗ[HolOs z] C'.stalk z}
    (hf : C.toMod.HomRegAt C'.toMod y f) (hg : C.toMod.HomRegAt C'.toMod y g)
    (he : ∀ᶠ p in punctOn D y U, ∀ v : C.stalk p.val.val,
      C'.offValue p (f p.val.val v) = C'.offValue p (g p.val.val v)) :
    ∀ᶠ z in 𝓝 y, f z = g z := by
  filter_upwards [hf.eventually,hg.eventually,punct_near he] with z hfz hgz hez
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨t,ht,hv⟩ := C.exists_regAt v
  obtain ⟨u,hu⟩ := C'.regAt_iff.mp (hfz.regAt ht)
  obtain ⟨w,hw⟩ := C'.regAt_iff.mp (hgz.regAt ht)
  have h : (↑u : Germ (punctOn D z U) F) = ↑w := by
    apply Germ.coe_eq.mpr
    have hp := (punct_nhds D z).comp (punctOn_val D z U)
    filter_upwards [hp.eventually hu,hp.eventually hw,hez] with p hpu hpw hp'
    exact (C'.offValue_rep p hpu).symm.trans ((hp' (t p.val.val)).trans (C'.offValue_rep p hpw))
  rw [← hv]
  exact Subtype.ext (hu.self_of_nhds.symm.trans (h.trans hw.self_of_nhds))

/-- Equality of ordinary *values* over `OffOn D U` determines the entire
sheaf map, including all boundary stalks. No local freeness is used. -/
theorem hom_ext_off {f g : C.toMod.Hom C'.toMod}
    (he : ∀ (p : OffOn D U) (v : C.stalk p.val.val),
      C'.offValue p (f p.val.val v) = C'.offValue p (g p.val.val v)) : f = g := by
  refine ModSh.Hom.ext (funext fun z ↦ ?_)
  exact (homRegAt_ext_off (f.homRegAt z) (g.homRegAt z) (Eventually.of_forall he)).self_of_nhds

theorem ActionNear.stalkMap_offValue (p : OffOn D U) (hA : ActionNear C C' p.val.val A)
    (v : C.stalk p.val.val) : C'.offValue p (hA.stalkMap v) = A p (C.offValue p v) := by
  obtain ⟨s,_,he⟩ := v.property
  exact (C'.offValue_rep p (hA.stalkMap_rep he).symm).trans (congrArg (A p) (C.offValue_rep p he).symm)

/-- Any regular local extension of the given pointwise operator agrees as
an actual germ of morphisms, not merely at the chosen centre. -/
theorem ActionNear.localMap_unique (hA : ActionNear C C' y A)
    {f : ∀ z, C.stalk z →ₗ[HolOs z] C'.stalk z} (hf : C.toMod.HomRegAt C'.toMod y f)
    (he : ∀ᶠ p in punctOn D y U, ∀ v : C.stalk p.val.val,
      C'.offValue p (f p.val.val v) = A p (C.offValue p v)) :
    ∀ᶠ z in 𝓝 y, f z = ActionNear.localMap C C' A z := by
  refine homRegAt_ext_off hf hA.homRegAt ?_
  have ht := (punct_nhds D y).comp (punctOn_val D y U)
  filter_upwards [he,ht.eventually hA.eventually] with p hp ha v
  change ActionNear C C' p.val.val A at ha
  rw [ha.localMap_eq, hp v, ha.stalkMap_offValue p v]

/-- An action at every centre of the given sheaf. For estimates only near one
centre or in an open set, use `ActionNear.homRegAt` instead. -/
def IsAction (C : FilteredReadings D U ι E H) (C' : FilteredReadings D U κ F K)
    (A : OffOn D U → E →ₗ[ℂ] F) : Prop := ∀ y, ActionNear C C' y A

namespace IsAction

/-- Global constructor from a slowly growing scalar majorant, uniform only
on the moving value spaces. -/
theorem of_slow {b : OffOn D U → ℝ}
    (hl : ∀ p s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (hb : ∀ p, ∀ v ∈ C.valueSpace p, ‖C'.metric p (A p v)‖ ≤ b p * ‖C.metric p v‖)
    (hs : ∀ z, ∀ a : Equation D z, Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) b) :
    IsAction C C' A :=
  fun _ ↦ ActionNear.of_slow (Eventually.of_forall hl) (Eventually.of_forall hb)
    (Eventually.of_forall hs)

theorem of_opNorm (T : OffOn D U → H →L[ℂ] K)
    (hl : ∀ p s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (he : ∀ p, ∀ v ∈ C.valueSpace p, C'.metric p (A p v) = T p (C.metric p v))
    (ht : ∀ z, ∀ a : Equation D z,
      Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖T p‖)) :
    IsAction C C' A :=
  fun _ ↦ ActionNear.of_opNorm T (Eventually.of_forall hl) (Eventually.of_forall he)
    (Eventually.of_forall ht)

/-- The global criterion with genuine operator norms on the metric images. -/
theorem of_valueOpNorm (T : (p : OffOn D U) → ↥((C.valueSpace p).map (C.metric p)) →L[ℂ] K)
    (hl : ∀ p s, C.LiftAt s p → C'.LiftAt (fun q ↦ A q (s q)) p)
    (he : ∀ p v, ∀ hv : v ∈ C.valueSpace p, C'.metric p (A p v) = T p ⟨C.metric p v, v, hv, rfl⟩)
    (ht : ∀ z, ∀ a : Equation D z,
      Slow (punctOn D z U) (fun p ↦ a.radius p.val.val) (fun p ↦ ‖T p‖)) :
    IsAction C C' A :=
  fun _ ↦ ActionNear.of_valueOpNorm T (Eventually.of_forall hl) (Eventually.of_forall he)
    (Eventually.of_forall ht)

theorem weight (hA : IsAction C C' A) (hs : C.Weight s y) :
    C'.Weight (fun p ↦ A p (s p)) y := (hA y).weight hs

theorem comp (hB : IsAction C' C'' B) (hA : IsAction C C' A) :
    IsAction C C'' (fun p ↦ (B p).comp (A p)) := fun z ↦ (hB z).comp (hA z)

/-- The induced morphism of the actual zero-weight analytic module sheaves. -/
def toHom (hA : IsAction C C' A) : C.toMod.Hom C'.toMod where
  stalk z := (hA z).stalkMap
  good := by
    refine Sheets.map_of_regAt fun z t ht ↦ ?_
    obtain ⟨v,hv⟩ := C.regAt_iff.mp ht
    refine C'.regAt_iff.mpr ⟨fun p ↦ A p (v p), ?_⟩
    filter_upwards [hv] with w hw using ((hA w).stalkMap_rep hw).symm

theorem toHom_stalk (hA : IsAction C C' A) (z : Y.ratPt) :
    hA.toHom.stalk z = (hA z).stalkMap := rfl

theorem toHom_rep (hA : IsAction C C' A) {g : C.stalk y}
    (he : (↑s : Germ (punctOn D y U) E) = g.val) :
    (hA.toHom y g).val = ↑(fun p ↦ A p (s p)) := (hA y).stalkMap_rep he

theorem toHom_sectionOf (hA : IsAction C C' A) (hs : C.Weight s y) :
    hA.toHom y (C.sectionOf s y) = C'.sectionOf (fun p ↦ A p (s p)) y :=
  Subtype.ext ((hA.toHom_rep (C.sectionOf_val hs).symm).trans (C'.sectionOf_val (hA.weight hs)).symm)

theorem toHom_offValue (hA : IsAction C C' A) (p : OffOn D U) (v : C.stalk p.val.val) :
    C'.offValue p (hA.toHom p.val.val v) = A p (C.offValue p v) :=
  (hA _).stalkMap_offValue p v

/-- Uniqueness only refers to evaluations on the punctured part. -/
theorem existsUnique_hom (hA : IsAction C C' A) :
    ∃! f : C.toMod.Hom C'.toMod, ∀ (p : OffOn D U) (v : C.stalk p.val.val),
      C'.offValue p (f p.val.val v) = A p (C.offValue p v) :=
  ⟨hA.toHom,hA.toHom_offValue,fun _ hf ↦ hom_ext_off fun p v ↦
    (hf p v).trans (hA.toHom_offValue p v).symm⟩

theorem toHom_congr (hA : IsAction C C' A) (hA' : IsAction C C' A')
    (he : ∀ p, ∀ v ∈ C.valueSpace p, A p v = A' p v) : hA.toHom = hA'.toHom := by
  apply hom_ext_off
  intro p v
  rw [hA.toHom_offValue, hA'.toHom_offValue]
  exact he _ _ (C.offValue_mem p v)

theorem toHom_comp (hB : IsAction C' C'' B) (hA : IsAction C C' A) :
    (hB.comp hA).toHom = hB.toHom.comp hA.toHom :=
  ModSh.Hom.ext (funext fun z ↦ (hB z).stalkMap_comp (hA z))

theorem identity (C : FilteredReadings D U ι E H) (hD : IsClosed D) :
    IsAction C C (fun _ ↦ LinearMap.id) := by
  intro z
  refine ActionNear.of_bounded hD (M := 1) (Eventually.of_forall fun _ _ hs ↦ hs) ?_
  filter_upwards with p v _
  rw [one_mul, LinearMap.id_apply]

theorem toHom_id (C : FilteredReadings D U ι E H) (hD : IsClosed D) :
    (identity C hD).toHom = ModSh.Hom.id C.toMod := by
  apply hom_ext_off
  intro p v
  exact (identity C hD).toHom_offValue p v

end IsAction

#print axioms ActionNear.of_slow
#print axioms ActionNear.of_small
#print axioms ActionNear.of_bounded
#print axioms ActionNear.of_opNorm
#print axioms ActionNear.of_valueOpNorm
#print axioms ActionNear.weight
#print axioms ActionNear.comp
#print axioms ActionNear.stalkMap_comp
#print axioms ActionNear.homRegAt
#print axioms homRegAt_ext_off
#print axioms ActionNear.localMap_unique
#print axioms hom_ext_off
#print axioms IsAction.of_slow
#print axioms IsAction.of_opNorm
#print axioms IsAction.of_valueOpNorm
#print axioms IsAction.toHom
#print axioms IsAction.toHom_stalk
#print axioms IsAction.toHom_rep
#print axioms IsAction.toHom_sectionOf
#print axioms IsAction.toHom_congr
#print axioms IsAction.toHom_id
#print axioms IsAction.toHom_comp
#print axioms IsAction.existsUnique_hom

end Positive.Active.Deng.FilteredReadings
end
