import BoundaryPoint
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! # Transverse discs on the actual complex analytic space of an SNC pair

A holomorphic arc induces a homomorphism on local rings with values in germs.
Use an analytic chart extending the active SNC parameters, and translate a
coordinate line through the point to obtain an arc with first-order contact.
-/
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open scoped Topology ENat
namespace Positive.OrderComparison
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {x : X.pt ℂ}

/-- Restrict local functions to an actual holomorphic parameter. -/
theorem discMap_of_hol {p : ℂ → X.pt ℂ} (hp : HolAt p 0) (hx : p 0 = x) :
    ∃ A : DiscMap (X.Os x.support), ∀ f : X.Raw, X.RegAt x.support f →
      A.eval (f x.support) =ᶠ[𝓝 (0 : ℂ)] fun z => (p z).eval f := by
  subst x
  choose r hr er using fun a : X.Os (p 0).support => X.exists_regAt a
  let u (a : X.Os (p 0).support) (z : ℂ) := (p z).eval (r a)
  have hu (a) : AnalyticAt ℂ (u a) 0 := ((hr a).holAt_eval.comp hp).analyticAt
  have he (a) (f : X.Raw) (hf : X.RegAt (p 0).support f) (e : f (p 0).support = a) :
      u a =ᶠ[𝓝 (0 : ℂ)] fun z => (p z).eval f := by
    have ht := (Scheme.pt.continuous_support.continuousAt.tendsto.comp hp.continuousAt.tendsto)
    filter_upwards [ht.eventually ((hr a).eventuallyEq hf ((er a).trans e.symm))] with z hz
    exact congrArg (p z).evalOs hz
  let m : X.Os (p 0).support →+* Filter.Germ (𝓝 (0 : ℂ)) ℂ :=
    { toFun := fun a => ↑(u a)
      map_one' := by
        rw [← Filter.Germ.coe_one, Filter.Germ.coe_eq]
        filter_upwards [he 1 1 (X.regAt_one _) rfl] with z h
        exact h.trans (map_one _)
      map_mul' := by
        intro a b
        rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
        have e := he (a*b) (r a * r b) ((hr a).mul (hr b)) (by simp [er])
        filter_upwards [e] with z h
        exact h.trans (map_mul (p z).eval _ _)
      map_zero' := by
        rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
        filter_upwards [he 0 0 (X.regAt_zero _) rfl] with z h
        exact h.trans (map_zero _)
      map_add' := by
        intro a b
        rw [← Filter.Germ.coe_add, Filter.Germ.coe_eq]
        have e := he (a+b) (r a + r b) ((hr a).add (hr b)) (by simp [er])
        filter_upwards [e] with z h
        exact h.trans (map_add (p z).eval _ _) }
  exact ⟨⟨m,u,hu,fun _ => rfl⟩,fun f hf => he _ f hf rfl⟩

variable {ι : Type} [Fintype ι] {I : ι → X.IdealSheafData} {π : X ⟶ Sp ℂ}

/-- A holomorphic arc with a genuine SNC local equation equal to its parameter. -/
theorem coordinate_arc (hs : π.SNC I) (i : ι) (hx : x.support ∈ (I i).support) :
    ∃ (p : ℂ → X.pt ℂ) (f : X.Raw), HolAt p 0 ∧ p 0 = x ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), π.pt (p z) = π.pt x) ∧
      X.RegAt x.support f ∧ (I i).stalk x.support = Ideal.span {f x.support} ∧
      (fun z => (p z).eval f) =ᶠ[𝓝 (0 : ℂ)] id := by
  classical
  obtain ⟨w,hw⟩ := (hs.sncAt x.support).exists_raw
  obtain ⟨hc,hr,_⟩ := hw.self_of_nhds
  let ι' := Scheme.Hom.active x.support I
  let j : ι' := ⟨i,hx⟩
  obtain ⟨n,e,he,heq⟩ := hc.exists_ptChart (x := x) w (fun k => (hr k).1)
  have hz : x.eval (w j) = 0 := by
    by_contra hn
    have ene := (mem_support_iff_stalk_ne_top _).mp hx
    apply ene
    rw [(show (I i).stalk x.support = _ from (hr j).2), Ideal.span_singleton_eq_top]
    exact (x.eval_ne_zero_iff _).mp hn
  let v : ℂ → (Sp ℂ).pt ℂ × (ι' → ℂ) × Cn n :=
    fun z => ((e x).1, (fun k => (e x).2.1 k + z), (e x).2.2)
  have hv : HolAt v 0 := by
    exact regAt_const.prodMk ((regAt_pi.mpr fun k => regAt_const.add regAt_id).prodMk regAt_const)
  have h0 : v 0 = e x := by simp [v]
  have hmem : v 0 ∈ e.target := h0.symm ▸ e.map_source he
  refine ⟨e.symm ∘ v, w j, (e.symm_regAt hmem).comp hv, ?_, ?_, (hr j).1, (hr j).2, ?_⟩
  · rw [Function.comp_apply, h0, e.left_inv he]
  · filter_upwards [hv.continuousAt.tendsto.eventually (e.eventually_right_inv hmem)] with z h
    rw [Function.comp_apply, ← (heq _).1, h]
    exact (heq x).1
  · filter_upwards [hv.continuousAt.tendsto.eventually (e.eventually_right_inv hmem)] with z h
    rw [Function.comp_apply, ← (heq _).2 j, h]
    change (e x).2.1 j + z = z
    rw [(heq x).2 j, hz, zero_add]

#print axioms discMap_of_hol
#print axioms coordinate_arc
end
end Positive.OrderComparison
