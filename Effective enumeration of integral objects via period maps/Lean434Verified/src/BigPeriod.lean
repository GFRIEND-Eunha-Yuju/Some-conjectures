import BigDiscrete

/-! # Countable orbit identification is enough to detect bigness

We extend the local rank argument of `PositiveImmersion` and `PositiveImmLine`.
The fibre needs only be totally disconnected on a neighbourhood of each point.
In particular, ratio equality may identify a whole countable group orbit of
lift values. No properness or discreteness of the group action is needed.
-/
open Filter Topology Metric Module
namespace Positive.Light
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

/-- Local topological lightness, with no uniform choice of neighbourhood. -/
def At {E F : Type} [TopologicalSpace E] (f : E → F) (x : E) : Prop :=
  ∃ V ∈ 𝓝 x, IsTotallyDisconnected {y | y ∈ V ∧ f y = f x}

/-- A continuous lift with isolated fibres detects lightness even after allowing
all changes in a countable group, which need not act properly. -/
theorem of_orbits {E F P G : Type} [TopologicalSpace E] [MetricSpace P]
    [Group G] [Countable G] [MulAction G P] {f : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) (p : E → P) (hc : ContinuousOn p s)
    (hiso : ∀ a ∈ s, ∀ᶠ b in 𝓝 a, p b = p a → b = a)
    (horb : ∀ y ∈ s, f y = f x → ∃ g : G, g • p x = p y) : At f x := by
  refine ⟨s, hs.mem_nhds hx, ?_⟩
  intro t ht hcon
  have hts : t ⊆ s := fun y hy => (ht hy).1
  have hsub : p '' t ⊆ Set.range (fun g : G => g • p x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact horb y (hts hy) (ht hy).2
  have hi := (Set.countable_range (fun g : G => g • p x)).isTotallyDisconnected _ hsub
    (hcon.image p (hc.mono hts))
  have hd : IsDiscrete t := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro a ha
    obtain ⟨u,hu,ho,ha'⟩ := mem_nhds_iff.mp (hiso a (hts ha))
    refine ⟨u, ho, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨ha', ha⟩)⟩
    intro b hb
    exact hu hb.1 (hi ⟨_,hb.2,rfl⟩ ⟨_,ha,rfl⟩)
  have : DiscreteTopology t := isDiscrete_iff_discreteTopology.mp hd
  exact (totallyDisconnectedSpace_subtype_iff.mp (inferInstance : TotallyDisconnectedSpace t))
    _ (Set.Subset.refl t) hcon

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem imm_change_derivative {f : E → F} (D : E →L[ℂ] F) (L : F →L[ℂ] E)
    {x : E} {B : E →L[ℂ] F} (hb : HasFDerivAt f B x) :
    HasFDerivAt (fun z => z + L (f z - D z))
      (ContinuousLinearMap.id ℂ E + L.comp (B - D)) x :=
  (hasFDerivAt_id (𝕜 := ℂ) x).add (L.hasFDerivAt.comp x (hb.sub D.hasFDerivAt))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem imm_transform {f : E → F} (D : E →L[ℂ] F) (L : F →L[ℂ] E)
    (hl : ∀ x, D (L (D x)) = D x) {J : E → E} {y : E}
    (hj : DifferentiableAt ℂ J y) (hf : DifferentiableAt ℂ f (J y))
    (he : ∀ᶠ z in 𝓝 y, J z + L (f (J z) - D (J z)) = z) :
    ∀ v, fderiv ℂ f (J y) (fderiv ℂ J y v) = 0 → D v = 0 := by
  have hd := (imm_change_derivative D L hf.hasFDerivAt).comp y hj.hasFDerivAt
  have hid := hd.unique ((hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq he)
  intro v hv
  have hv' := congrArg (fun T : E →L[ℂ] E => D (T v)) hid
  change D (fderiv ℂ J y v + L (fderiv ℂ f (J y) (fderiv ℂ J y v) -
    D (fderiv ℂ J y v))) = D v at hv'
  rw [hv, zero_sub, map_neg, map_add, map_neg, hl, add_neg_cancel] at hv'
  exact hv'.symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem line_zero {g : E → F} {a v : E}
    (hg : ∀ᶠ x in 𝓝 a, ∃ L : E →L[ℂ] F, HasFDerivAt g L x ∧ L v = 0)
    (hi : At g a) : v = 0 := by
  obtain ⟨s,hs,hdc⟩ := hi
  let line : ℂ → E := fun z => a + z • v
  have hline (z : ℂ) : HasDerivAt line v z := by
    simpa [line] using ((hasDerivAt_id' z).smul_const v).const_add a
  have ht : Tendsto line (𝓝 0) (𝓝 a) := by
    have h := (hline 0).continuousAt.tendsto
    rw [show line 0 = a by simp [line]] at h
    exact h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hg.and (show ∀ᶠ y in 𝓝 a, y ∈ s from hs)))
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt (g ∘ line) 0 z := by
    obtain ⟨L, hL, hv⟩ := (hb (mem_ball.mp hz)).1
    rw [← hv]
    exact hL.comp_hasDerivAt z (hline z)
  obtain ⟨z, hz, hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r from ball_mem_nhds _ hr)).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ)).exists
  have hsub : line '' ball (0 : ℂ) r ⊆ {y | y ∈ s ∧ g y = g a} := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨(hb (mem_ball.mp hy)).2, ?_⟩
    have he : (g ∘ line) y = (g ∘ line) 0 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun {x} hx => (hd x hx).deriv) hy (mem_ball_self hr)
    simpa only [Function.comp_apply, show line 0 = a by simp [line]] using he
  have hsing := hdc _ hsub ((convex_ball (0 : ℂ) r).isPreconnected.image line
    (fun z _ => (hline z).continuousAt.continuousWithinAt))
  have ha : line z = a := hsing ⟨z,hz,rfl⟩ ⟨0,mem_ball_self hr,by simp [line]⟩
  have hv : z • v = 0 := add_left_cancel (show a + z • v = a + 0 by
    rw [add_zero]; exact ha)
  exact (smul_eq_zero.mp hv).resolve_left hne

theorem immersion_exists {f : E → F} {s : Set E} (ho : IsOpen s) (hn : s.Nonempty)
    (hf : ∀ x ∈ s, ContDiffAt ℂ 1 f x)
    (hi : ∀ x ∈ s, At f x) :
    ∃ x ∈ s, Function.Injective (fderiv ℂ f x) := by
  obtain ⟨a,ha,hmin⟩ := imm_min_kernel (fderiv ℂ f) hn
  let D := fderiv ℂ f a
  obtain ⟨L,hl⟩ := imm_inverse D
  let H : E → E := fun z => z + L (f z - D z)
  have hc : ContDiffAt ℂ 1 H a :=
    contDiffAt_id.add (L.contDiff.contDiffAt.comp a ((hf a ha).sub D.contDiff.contDiffAt))
  have hd : HasFDerivAt H (ContinuousLinearMap.id ℂ E) a := by
    have h := imm_change_derivative D L ((hf a ha).differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt H (ContinuousLinearMap.id ℂ E + L.comp (D - D)) a at h
    simpa using h
  obtain ⟨J,hj,hcJ,he,hJ⟩ := imm_local_inverse hc hd
  have ht : Tendsto J (𝓝 (H a)) (𝓝 a) := by simpa only [hj] using hcJ.tendsto
  have hiJ : At (f ∘ J) (H a) := by
    obtain ⟨s',hs',hdisc⟩ := hi a ha
    refine ⟨{y | H (J y) = y ∧ J y ∈ s' ∧ DifferentiableAt ℂ J y},
      he.and ((ht.eventually (show ∀ᶠ y in 𝓝 a, y ∈ s' from hs')).and hJ), ?_⟩
    intro t hts hcon
    have hsub : J '' t ⊆ {y | y ∈ s' ∧ f y = f a} := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hts hy).1.2.1, by simpa only [Function.comp_apply, hj] using (hts hy).2⟩
    have hsing := hdisc _ hsub (hcon.image J fun y hy =>
      (hts hy).1.2.2.continuousAt.continuousWithinAt)
    intro y hy z hz
    exact (hts hy).1.1.symm.trans ((congrArg H (hsing ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩)).trans
      (hts hz).1.1)
  refine ⟨a,ha,?_⟩
  have hk : ∀ v, D v = 0 → v = 0 := by
    intro v hv
    refine line_zero (g := f ∘ J) (a := H a) (v := v) ?_ hiJ
    filter_upwards [hJ, ht.eventually (ho.eventually_mem ha), eventually_eventually_nhds.mpr he]
      with y hy hsy hey
    have hfy := (hf _ hsy).differentiableAt one_ne_zero
    exact ⟨_, hfy.hasFDerivAt.comp y hy.hasFDerivAt,
      imm_kernel D (fderiv ℂ f (J y)) (fderiv ℂ J y) (hmin _ hsy)
        (imm_transform D L hl hy hfy hey) v hv⟩
  intro x y hxy
  exact sub_eq_zero.mp (hk (x - y) (by rw [map_sub, sub_eq_zero]; exact hxy))

end
end Positive.Light

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Global sections whose ratios distinguish the period lift up to a countable orbit.
An injective or immersive system of ratios is not required. -/
theorem big_from_period_orbits {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)
    (d : ℕ) (hd : 0 < d) (s : X.Raw) (hs : (L^d).Reg s)
    {m : ℕ} (t : Fin m → X.Raw) (ht : ∀ i, (L^d).Reg (t i))
    (u : E → X.pt ℂ) (he : finrank ℂ E = dim X)
    {V : Set E} (ho : IsOpen V) (hn : V.Nonempty)
    (hu : ∀ y ∈ V, π.pt (u y) = Sp.pt (RingHom.id ℂ) ∧ (u y).eval s ≠ 0)
    (ha : ∀ x ∈ V, AnalyticAt ℂ (fun y i => (u y).eval (t i) / (u y).eval s) x)
    {P G : Type} [MetricSpace P] [Group G] [Countable G] [MulAction G P]
    (p : E → P) (hc : ContinuousOn p V)
    (hi : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, p y = p x → y = x)
    (horb : ∀ x ∈ V, ∀ y ∈ V,
      (∀ i, (u y).eval (t i) / (u y).eval s = (u x).eval (t i) / (u x).eval s) →
      ∃ a : G, a • p x = p y) : Big L := by
  let g : E → Fin m → ℂ := fun y i => (u y).eval (t i) / (u y).eval s
  have iso : ∀ x ∈ V, Light.At g x := fun x hx =>
    Light.of_orbits (G := G) ho hx p hc hi (fun y hy h => horb x hx y hy (congrFun h))
  obtain ⟨x,hx,hj⟩ := Light.immersion_exists (f := g) ho hn (fun y hy => (ha y hy).contDiffAt) iso
  obtain ⟨j, -, hsur⟩ := project_minor he (fderiv ℂ g x).toLinearMap hj
  let P : (Fin m → ℂ) →L[ℂ] (Fin (dim X) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
  have hag : AnalyticAt ℂ g x := ha x hx
  refine big_from_chart π L d hd s hs (t ∘ j) (fun i => ht _) u x ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hx] with y hy using hu y hy
  · exact (P.analyticAt _).comp hag
  · change Function.Surjective (fderiv ℂ (P ∘ g) x)
    rw [(P.hasFDerivAt.comp x hag.differentiableAt.hasFDerivAt).fderiv]
    exact hsur

#print axioms Light.of_orbits
#print axioms Light.immersion_exists
#print axioms big_from_period_orbits
end
end Positive
