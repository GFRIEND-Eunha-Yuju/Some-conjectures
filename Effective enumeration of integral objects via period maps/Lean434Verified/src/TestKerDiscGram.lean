import TestKerDiscGauge
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 1940
open scoped ComplexConjugate ContDiff
namespace Positive.Active.Deng.SatSingular.GraphKernel
open Higgs.Plucker PathGeneration HodgeAdapter TensorGrading GradeDet GraphReadChart GraphReadFree
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open GraphReadScalar
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [TopologicalSpace X] [Plots X] {x : X} {n : ℕ} {k : ℤ}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

variable {Y : Type} [TopologicalSpace Y] [Plots Y]
    {a : X → Y} {F : Y → Flag M} {γ : ℂ → Y} {c : ℂ → X}

omit [TopologicalSpace Y] [Plots Y] in
/-- On an arbitrary disc, produce a representative with pure value and pure
first derivative, preserving the projected column in the original marking. -/
theorem pure_disc_column {v : X → 𝕋} (hy : HasDim x n)
    (hq : HolAt (F ∘ a) x) (hh : ChartHorizontal {x} (F ∘ a))
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (v y)) x)
    (hm : ∀ᶠ y in 𝓝 x, v y ∈ (total ι (F (a y))).step k)
    (hd : ∀ w, tensorDerHol v x w ∈ (total ι (F (a x))).step k)
    (hc : HolAt c 0) (he : c 0 = x) (ha : a ∘ c =ᶠ[𝓝 0] γ) :
    ∃ u : ℂ → 𝕋, (∀ l : Dual ℂ 𝕋, HolAt (fun t ↦ l (u t)) 0) ∧
      u 0 ∈ (total ι (F (γ 0))).piece k ∧ tensorFDeriv u 0 1 ∈ (total ι (F (γ 0))).piece k ∧
      ∀ᶠ t in 𝓝 0, u t ∈ (total ι (F (γ t))).step k ∧
        (total ι (F (γ t))).proj k (u t) = (total ι (F (a (c t)))).proj k (v (c t)) := by
  subst x
  obtain ⟨z,hz,h0,h1,hp⟩ := pure_centre (v := v) (k := k) hy (Set.mem_singleton _) hq hh hv hm hd
  have hf : HolAt (F ∘ γ) 0 := (hq.comp hc).congr (ha.mono fun _ ht ↦ congrArg F ht)
  have hγ : a (c 0) = γ 0 := ha.self_of_nhds
  have hu (l : Dual ℂ 𝕋) : HolAt (fun t ↦ l ((z ∘ c) t)) 0 := (hz l).comp hc
  have hu1 : tensorFDeriv (z ∘ c) 0 1 ∈ (total ι (F (γ 0))).step k := by
    rw [← hγ, ← tensorDerHol_disc hc hz]
    exact h1 _
  have hum : ∀ᶠ t in 𝓝 0, (z ∘ c) t ∈ (total ι (F (γ t))).step k := by
    filter_upwards [hc.continuousAt.eventually hp,ha] with t ht hat
    rw [← hat]
    exact ht.1
  obtain ⟨u,hu',h0',h1',hp'⟩ := pure_first_jet (F := F ∘ γ) (v := z ∘ c) (k := k) hf hu hum hu1
  refine ⟨u,hu',?_,h1',?_⟩
  · rw [h0',← hγ]; exact h0
  · filter_upwards [hp',hc.continuousAt.eventually hp,ha] with t ht hz' hat
    refine ⟨ht.1,ht.2.trans ?_⟩
    simp only [Function.comp_apply]
    rw [← hat]
    exact hz'.2

/-- The disc is lifted through an ordinary-point chart just once, so that
the identity covers every entry of the Gram matrix in a single marking. -/
theorem projected_disc_jet {r : ℕ} (ha : HolIsoAt a x) (hy : HasDim x n)
    (hq : HolAt (F ∘ a) x) (hh : ChartHorizontal {x} (F ∘ a))
    (u : Fin r → X → 𝕋) (hu : ∀ i, ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u i y)) x)
    (hd : ∀ i w, tensorDerHol (u i) x w ∈ (total ι (F (a x))).step k)
    (G : Y → Matrix (Fin r) (Fin r) ℂ)
    (hm : ∀ᶠ y in 𝓝 x, (∀ i, u i y ∈ (total ι (F (a y))).step k) ∧
      G (a y) = Matrix.gram ℂ (fun i ↦
        tensorHodgeCoords (F (a y)) ι ((total ι (F (a y))).proj k (u i y))))
    (hγ : HolAt γ 0) (he : γ 0 = a x) :
    ∃ v : Fin r → ℂ → 𝕋,
      (∀ i, ∀ l : Dual ℂ 𝕋, AnalyticAt ℂ (fun t ↦ l (v i t)) 0) ∧
      (∀ i, v i 0 ∈ (total ι (F (γ 0))).piece k) ∧
      (∀ i, tensorFDeriv (v i) 0 1 ∈ (total ι (F (γ 0))).piece k) ∧
      ∀ᶠ t in 𝓝 0, (∀ i, v i t ∈ (total ι (F (γ t))).step k) ∧
        G (γ t) = Matrix.gram ℂ (fun i ↦
          tensorHodgeCoords (F (γ t)) ι ((total ι (F (γ t))).proj k (v i t))) := by
  obtain ⟨_,b,hb,hl,hr⟩ := ha
  let c := b ∘ γ
  have hc : HolAt c 0 := (show HolAt b (γ 0) by rw [he]; exact hb).comp hγ
  have hc0 : c 0 = x := by rw [show c 0 = b (γ 0) from rfl, he]; exact hl.self_of_nhds
  have hyγ : Tendsto γ (𝓝 0) (𝓝 (a x)) := he ▸ hγ.continuousAt.tendsto
  have hac : a ∘ c =ᶠ[𝓝 0] γ := hyγ.eventually hr
  have cols (i : Fin r) := pure_disc_column (v := u i) (k := k) hy hq hh (hu i)
    (hm.mono fun _ h ↦ h.1 i) (hd i) hc hc0 hac
  choose v hv using cols
  refine ⟨v, fun i l ↦ ((hv i).1 l).analyticAt, fun i ↦ (hv i).2.1, fun i ↦ (hv i).2.2.1, ?_⟩
  have ht : ∀ᶠ t in 𝓝 0, G (a (c t)) = Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F (a (c t))) ι ((total ι (F (a (c t)))).proj k (u i (c t)))) :=
    hc.continuousAt.eventually (by rw [hc0]; exact hm.mono fun _ h ↦ h.2)
  filter_upwards [ht,hac,eventually_all.mpr (fun i ↦ (hv i).2.2.2)] with t ht hat hv'
  refine ⟨fun i ↦ (hv' i).1,?_⟩
  have eq : a (c t) = γ t := hat
  rw [eq] at ht
  rw [ht]
  apply congrArg (Matrix.gram ℂ)
  funext i
  have hi := (hv' i).2
  rw [eq] at hi
  rw [hi]
end Positive.Active.Deng.SatSingular.GraphKernel
end
