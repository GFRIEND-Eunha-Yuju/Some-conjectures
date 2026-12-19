import DengWeightArrow
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-! # Changing logarithmic coframes on the interior

Restrict a logarithmic fibre functional to ordinary differentials. This gives
an algebraic tangent vector, which is determined by its values on one chart.
Comparing with the analytic tangent vector in that chart computes the values
on every other chart without any compatibility hypothesis on the coframes.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000

namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks
variable {Y : SchFT ℂ} {D : Set Y.X} {x : Y.ratPt} {n m : ℕ}
  {z : Fin n → Y.X.Os x.val.support} (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)
  {s : Fin n → Y.X.Raw} {w : Fin m → Y.X.Raw}
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

/-- Ordinary (not logarithms of) coordinates of a tuple of representatives. -/
def logFrameCoords (s : Fin n → Y.X.Raw) (p : Y.ratPt) : Cn n := fun i ↦ p.val.eval (s i)

/-- Restriction to ordinary differentials makes sense even on the boundary. -/
def tangentOfLog (d : Ω x →ₛₗ[fibreEval x] ℂ) : Y.π.Tangent x.val := by
  refine RingHom.Tangent.mk (fun a ↦ d (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x
    (logCotangent.dx Y.π D x.val.support a))) ?_ ?_ ?_
  · intro a b
    simp only [map_add]
  · intro a b
    have h : logCotangent.dx Y.π D x.val.support (a * b) =
        a • logCotangent.dx Y.π D x.val.support b + b • logCotangent.dx Y.π D x.val.support a :=
      ((logCotangent.family Y.π D).diff.stalk x.val.support).dx_mul a b
    rw [h]
    simp only [map_add, map_smulₛₗ, smul_eq_mul]
    change HolRing.value ((Y.π.anHolMap cxPt) x a) * _ +
      HolRing.value ((Y.π.anHolMap cxPt) x b) * _ = _
    rw [Y.π.value_anHolMap, Y.π.value_anHolMap]
  · intro a
    rw [← logCotangent.inclusion_dx, cotangent.dx_rel, map_zero, map_zero, map_zero]

theorem tangentOfLog_apply (d : Ω x →ₛₗ[fibreEval x] ℂ) (a : Y.X.Os x.val.support) :
    tangentOfLog d a = d (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x
      (logCotangent.dx Y.π D x.val.support a)) := rfl

/-- Compute `dlog` from the underlying ordinary tangent vector. -/
theorem logCoframeRaw_eq_div (hx : x.val.support ∉ D) (hw : x ∈ logFrameLocus D w)
    (d : Ω x →ₛₗ[fibreEval x] ℂ) (i : Fin m) :
    d (logCoframeRaw hD w i x) = tangentOfLog d (w i x.val.support) / logFrameCoords w x i := by
  have he := logCotangent.dx_α Y.π D (logChartSection hD.nc hw.2 i)
  rw [logChartSection_eq] at he
  rw [eq_div_iff (show logFrameCoords w x i ≠ 0 from interior_ne hD hw.2 hx i),
    mul_comm, logCoframeRaw_apply hD w hw.2, logCoframe_apply, tangentOfLog_apply, he,
    map_smulₛₗ, map_smulₛₗ, smul_eq_mul]
  change _ = HolRing.value ((Y.π.anHolMap cxPt) x (w i x.val.support)) * _
  rw [Y.π.value_anHolMap]
  rfl

/-- The algebraic and analytic tangent vectors agree, as can be checked on `z`. -/
theorem tangentOfLog_directional (hx : x.val.support ∉ D)
    (hs : ∀ i, Y.X.RegAt x.val.support (s i)) (he : ∀ i, s i x.val.support = z i) (u : Tg x) :
    tangentOfLog (directional hD c (derHol (logFrameCoords s) x u)) = Y.π.tgToTangent x u := by
  apply c.chart.bijective_tangentEval.1
  have ht := Scheme.Hom.tangentEval_tgToTangent (x := x) s hs u
  simp_rw [he] at ht
  rw [ht]
  funext i
  exact directional_dx hD c hx _ i

/-- Intrinsic form of the change of coframe; the two chart sizes are independent. -/
theorem directional_logCoframeRaw_derHol (hx : x.val.support ∉ D)
    (hs : ∀ i, Y.X.RegAt x.val.support (s i)) (he : ∀ i, s i x.val.support = z i)
    (hw : x ∈ logFrameLocus D w) (u : Tg x) (i : Fin m) :
    directional hD c (derHol (logFrameCoords s) x u) (logCoframeRaw hD w i x) =
      derHol (logFrameCoords w) x u i / logFrameCoords w x i := by
  rw [logCoframeRaw_eq_div hD hx hw, tangentOfLog_directional hD c hx hs he]
  exact congrArg (· / logFrameCoords w x i)
    (congrFun (Scheme.Hom.tangentEval_tgToTangent (x := x) w hw.1 u) i)

/-- For any holomorphic local inverse of the source coordinates, the numerator
is the ordinary Fréchet derivative of the actual transition map. Only the
left inverse identity as a germ is needed. -/
theorem directional_logCoframeRaw_fderiv (hx : x.val.support ∉ D)
    (hs : ∀ i, Y.X.RegAt x.val.support (s i)) (he : ∀ i, s i x.val.support = z i)
    {ψ : Cn n → Y.ratPt} (hψ : HolAt ψ (logFrameCoords s x))
    (hl : ψ ∘ logFrameCoords s =ᶠ[𝓝 x] id) (hw : x ∈ logFrameLocus D w)
    (v : Cn n) (i : Fin m) :
    directional hD c v (logCoframeRaw hD w i x) =
      fderiv ℂ (logFrameCoords w ∘ ψ) (logFrameCoords s x) v i / logFrameCoords w x i := by
  have hφ : HolIsoAt (logFrameCoords s) x :=
    holIsoAt_logFrame (D := D) s ⟨hs, by simp_rw [he]; exact c⟩
  obtain ⟨u, hu⟩ := ((bijective_derHol_iff ..).mpr hφ.bijective_dHol).2 v
  have e : ψ (logFrameCoords s x) = x := hl.eq_of_nhds
  have hχ : HolAt (logFrameCoords w) (ψ (logFrameCoords s x)) := by
    rw [e]; exact (holIsoAt_logFrame w hw).holAt
  have eq : logFrameCoords w =ᶠ[𝓝 x] fun t ↦ (logFrameCoords w ∘ ψ) (logFrameCoords s t) :=
    (hl.fun_comp (logFrameCoords w)).symm
  have h := derHol_fun (hχ.comp hψ) hφ.holAt u
  rw [hu] at h
  rw [← h, ← derHol_congr eq, ← hu]
  exact directional_logCoframeRaw_derHol hD c hx hs he hw u i

/-- The full functional, not just one coordinate value, transforms by the
ordinary Jacobian on tangent vectors. -/
theorem directional_change (hx : x.val.support ∉ D)
    (hs : ∀ i, Y.X.RegAt x.val.support (s i)) (he : ∀ i, s i x.val.support = z i)
    {ψ : Cn n → Y.ratPt} (hψ : HolAt ψ (logFrameCoords s x))
    (hl : ψ ∘ logFrameCoords s =ᶠ[𝓝 x] id) (hw : x ∈ logFrameLocus D w) (v : Cn n) :
    directional hD c v = directional hD hw.2
      (fderiv ℂ (logFrameCoords w ∘ ψ) (logFrameCoords s x) v) := by
  apply (logCoframe hD hw.2).ext
  intro i
  rw [directional_basis, ← logCoframeRaw_apply hD w hw.2]
  exact directional_logCoframeRaw_fderiv hD c hx hs he hψ hl hw v i

/-- The source chart alone suffices. Choose its representatives and a single
inverse once, simultaneously for every target coframe and every direction. -/
theorem exists_logChange (hx : x.val.support ∉ D) :
    ∃ (s : Fin n → Y.X.Raw) (ψ : Cn n → Y.ratPt),
      x ∈ logFrameLocus D s ∧ (∀ i, s i x.val.support = z i) ∧
      HolAt ψ (logFrameCoords s x) ∧ ψ ∘ logFrameCoords s =ᶠ[𝓝 x] id ∧
      logFrameCoords s ∘ ψ =ᶠ[𝓝 (logFrameCoords s x)] id ∧
      ∀ {m : ℕ} (w : Fin m → Y.X.Raw), x ∈ logFrameLocus D w → ∀ v i,
        directional hD c v (logCoframeRaw hD w i x) =
          fderiv ℂ (logFrameCoords w ∘ ψ) (logFrameCoords s x) v i / logFrameCoords w x i := by
  choose s hs he using fun i ↦ Y.X.exists_regAt (z i)
  have h : x ∈ logFrameLocus D s := ⟨hs, by simp_rw [he]; exact c⟩
  have hφ : HolIsoAt (logFrameCoords s) x := holIsoAt_logFrame s h
  obtain ⟨ψ, hψ, hl, hr⟩ := hφ.exists_inverse
  exact ⟨s, ψ, h, he, hψ, hl, hr, fun _ hw ↦
    directional_logCoframeRaw_fderiv hD c hx hs he hψ hl hw⟩

namespace WeightChart
variable {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {V W H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : WeightChart D P B V W)

/-- On an overlap the test of the extended column uses only the original
punctured coefficients and the ordinary Jacobian divided by target coordinates. -/
theorem test_fderiv (hx : x.val.support ∉ D) (hU : x ∈ C.U)
    (hs : ∀ i, Y.X.RegAt x.val.support (s i)) (he : ∀ i, s i x.val.support = z i)
    {ψ : Cn n → Y.ratPt} (hψ : HolAt ψ (logFrameCoords s x))
    (hl : ψ ∘ logFrameCoords s =ᶠ[𝓝 x] id) (b : B x →ₛₗ[fibreEval x] H)
    (v : Cn n) (j : Fin C.r) :
    C.test hD ⟨⟨x, hx⟩, hU⟩ b (directional hD c v) j =
      ∑ ik : Fin C.t × Fin C.n, C.A ik.2 ⟨⟨x, hx⟩, hU⟩ (Pi.single j 1) ik.1 •
        (fderiv ℂ (logFrameCoords C.w ∘ ψ) (logFrameCoords s x) v ik.2 /
          logFrameCoords C.w x ik.2) • b (C.v ik.1 x) := by
  unfold test
  refine Finset.sum_congr rfl fun ik _ ↦ ?_
  rw [directional_logCoframeRaw_fderiv hD c hx hs he hψ hl (C.locus hU)]

end WeightChart

#print axioms logFrameCoords
#print axioms tangentOfLog
#print axioms tangentOfLog_apply
#print axioms logCoframeRaw_eq_div
#print axioms tangentOfLog_directional
#print axioms directional_logCoframeRaw_derHol
#print axioms directional_logCoframeRaw_fderiv
#print axioms directional_change
#print axioms exists_logChange
#print axioms WeightChart.test_fderiv
end Positive.Active.Deng.BlockRead
end
