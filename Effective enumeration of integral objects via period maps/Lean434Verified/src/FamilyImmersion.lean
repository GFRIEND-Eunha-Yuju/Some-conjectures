import InfiniteAnalytic
import InfiniteRank
import InfiniteKernel

/-! # Extracting a finite immersive projection from a family of scalar observations

At a point of minimal common kernel, select finitely many coordinates with
that same kernel. Straighten their derivative. In these coordinates every
remaining observation is locally constant along the discarded directions.
A totally disconnected fibre then forces those directions to be zero.
-/
open Filter Topology Metric Module
namespace Positive.Light
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem finite_immersion {s : Set E} (ho : IsOpen s) (hn : s.Nonempty) (g : E → I → ℂ)
    (hg : ∀ x ∈ s, ∀ i, ContDiffAt ℂ 1 (fun z => g z i) x)
    (hi : ∀ x ∈ s, At g x) :
    ∃ (a : E) (_ : a ∈ s) (m : ℕ) (j : Fin m → I),
      Function.Injective (fderiv ℂ (fun z k => g z (j k)) a) := by
  let A := fun (x : E) (i : I) => fderiv ℂ (fun z => g z i) x
  let W := fun (x : E) => ⨅ i, LinearMap.ker (A x i).toLinearMap
  obtain ⟨a,ha,hmin⟩ := min_family_kernel A hn
  obtain ⟨m,j,hj⟩ := finite_kernel (A a)
  let f := fun (z : E) (k : Fin m) => g z (j k)
  have hf (x : E) (hx : x ∈ s) : ContDiffAt ℂ 1 f x := contDiffAt_pi.mpr fun k => hg x hx _
  have hder (x : E) (hx : x ∈ s) : fderiv ℂ f x = ContinuousLinearMap.pi (A x ∘ j) :=
    (hasFDerivAt_pi.mpr fun i => ((hg x hx (j i)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  let D := fderiv ℂ f a
  have hW (x : E) (hx : x ∈ s) : W x ≤ (fderiv ℂ f x).toLinearMap.ker := by
    rw [hder x hx]
    exact kernel_subfamily_le j (A x)
  have hker : D.toLinearMap.ker = W a := by
    refine le_antisymm ?_ (hW _ ha)
    refine le_iInf fun i v hv => ?_
    change fderiv ℂ f a v = 0 at hv
    rw [hder a ha] at hv
    exact hj v (fun k => congrFun hv k) i
  obtain ⟨L,hl⟩ := imm_inverse D
  let H : E → E := fun z => z + L (f z - D z)
  have hc : ContDiffAt ℂ 1 H a :=
    contDiffAt_id.add (L.contDiff.contDiffAt.comp a ((hf a ha).sub D.contDiff.contDiffAt))
  have hd : HasFDerivAt H (ContinuousLinearMap.id ℂ E) a := by
    have h := imm_change_derivative D L ((hf a ha).differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt H (ContinuousLinearMap.id ℂ E + L.comp (D - D)) a at h
    simpa using h
  obtain ⟨J,hja,hcJ,he,hJ⟩ := imm_local_inverse hc hd
  have ht : Tendsto J (𝓝 (H a)) (𝓝 a) := by simpa only [hja] using hcJ.tendsto
  have hiJ : At (g ∘ J) (H a) := by
    obtain ⟨s',hs',hdisc⟩ := hi a ha
    refine ⟨{y | H (J y) = y ∧ J y ∈ s' ∧ DifferentiableAt ℂ J y},
      he.and ((ht.eventually (show ∀ᶠ y in 𝓝 a, y ∈ s' from hs')).and hJ), ?_⟩
    intro t hts hcon
    have hsub : J '' t ⊆ {y | y ∈ s' ∧ g y = g a} := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hts hy).1.2.1, by simpa only [Function.comp_apply, hja] using (hts hy).2⟩
    have hsing := hdisc _ hsub (hcon.image J fun y hy =>
      (hts hy).1.2.2.continuousAt.continuousWithinAt)
    intro y hy z hz
    exact (hts hy).1.1.symm.trans ((congrArg H (hsing ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩)).trans
      (hts hz).1.1)
  refine ⟨a,ha,m,j,?_⟩
  have hk : ∀ v, D v = 0 → v = 0 := by
    intro v hv
    refine line_zero_family (g := g ∘ J) (a := H a) (v := v) ?_ hiJ
    filter_upwards [hJ, ht.eventually (ho.eventually_mem ha), eventually_eventually_nhds.mpr he]
      with y hy hsy hey
    have hfy := (hf _ hsy).differentiableAt one_ne_zero
    have hwt := family_kernel D (fderiv ℂ f (J y)) (fderiv ℂ J y) (W (J y)) (hW _ hsy)
      (by rw [hker]; exact hmin _ hsy) (imm_transform D L hl hy hfy hey) v hv
    intro i
    have hgi := ((hg _ hsy i).differentiableAt one_ne_zero).hasFDerivAt
    have hle : W (J y) ≤ LinearMap.ker (A (J y) i).toLinearMap := iInf_le _ i
    exact ⟨_, hgi.comp y hy.hasFDerivAt, LinearMap.mem_ker.mp (hle hwt)⟩
  intro x y hxy
  exact sub_eq_zero.mp (hk (x - y) (by rw [map_sub, sub_eq_zero]; exact hxy))

#print axioms finite_immersion
end
end Positive.Light
