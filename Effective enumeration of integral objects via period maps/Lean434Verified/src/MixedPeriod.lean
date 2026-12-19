import FamilyImmersion
import CommonDenominator

/-! # Bigness from observations of arbitrary positive tensor degrees

No finiteness or countability hypothesis is made on the index type of sections.
The differential detects finitely many coordinates; only then do we clear their
denominators.  We keep a nonvanishing positive-degree section for dimension zero.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Filter Topology Module
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem big_from_mixed_period_orbits {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (s t : I → X.Raw)
    (hs : ∀ i, (L^d i).Reg (s i)) (ht : ∀ i, (L^d i).Reg (t i))
    (e : ℕ) (he₀ : 0 < e) (s₀ : X.Raw) (hs₀ : (L^e).Reg s₀)
    (u : E → X.pt ℂ) (he : finrank ℂ E = dim X)
    {V : Set E} (ho : IsOpen V) (hn : V.Nonempty)
    (hu : ∀ y ∈ V, π.pt (u y) = Sp.pt (RingHom.id ℂ) ∧ (u y).eval s₀ ≠ 0 ∧
      ∀ i, (u y).eval (s i) ≠ 0)
    (ha : ∀ x ∈ V, ∀ i, AnalyticAt ℂ (fun y => (u y).eval (t i) / (u y).eval (s i)) x)
    {P G : Type} [MetricSpace P] [Group G] [Countable G] [MulAction G P]
    (p : E → P) (hc : ContinuousOn p V)
    (hi : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, p y = p x → y = x)
    (horb : ∀ x ∈ V, ∀ y ∈ V,
      (∀ i, (u y).eval (t i) / (u y).eval (s i) = (u x).eval (t i) / (u x).eval (s i)) →
      ∃ a : G, a • p x = p y) : Big L := by
  let g : E → I → ℂ := fun y i => (u y).eval (t i) / (u y).eval (s i)
  have iso : ∀ x ∈ V, Light.At g x := fun x hx =>
    Light.of_orbits (G := G) ho hx p hc hi (fun y hy h => horb x hx y hy (congrFun h))
  obtain ⟨x,hx,m,j,hj⟩ := Light.finite_immersion ho hn g (fun y hy i => (ha y hy i).contDiffAt) iso
  let f := fun y (i : Fin m) => g y (j i)
  obtain ⟨k, -, hsur⟩ := project_minor he (fderiv ℂ f x).toLinearMap hj
  let P : (Fin m → ℂ) →L[ℂ] (Fin (dim X) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (k i)
  let l := j ∘ k
  obtain ⟨n,hn',b,a,hb,hreg,hr⟩ := common_denominator L (d ∘ l) (fun i => hd _)
    (s ∘ l) (t ∘ l) (fun i => hs _) (fun i => ht _) e he₀ s₀ hs₀
  have hr' (y : E) (hy : y ∈ V) := hr (u y) (hu y hy).2.1 (fun i => (hu y hy).2.2 (l i))
  have hf : AnalyticAt ℂ f x := analyticAt_pi_iff.mpr (fun i => ha x hx (j i))
  have hEq : (P ∘ f) =ᶠ[𝓝 x] (fun y i => (u y).eval (a i) / (u y).eval b) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact funext fun i => ((hr' y hy).2 i).symm
  refine big_from_chart π L n hn' b hb a hreg u x ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hx] with y hy using ⟨(hu y hy).1, (hr' y hy).1⟩
  · exact ((P.analyticAt _).comp hf).congr hEq
  · rw [← hEq.fderiv_eq, (P.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv]
    exact hsur

#print axioms big_from_mixed_period_orbits
end
end Positive
