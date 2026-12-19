import DengDifferentialGlue
import HiggsSNCWeight
import DengWeightHiggs

/-! # Extending the punctured differential in zero-weight frames

The coefficients on the whole chart are obtained from the growth estimates,
not from an extension of a matrix on the open stratum. Only the target frame
has to generate the entire weight lattice. The source columns need only have
weight zero. We keep the original open, including every intersection of faces.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng
open HodgeAdapter
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {t r n : ℕ}
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : OffOn D U → Cn r →ₗ[ℂ] V} {l : OffOn D U → Cn t →ₗ[ℂ] W}

/-- The neighbourhood definition suffices for a section over a fixed open. -/
theorem zeroWeight_of_near {s : OffOn D U → Cn t}
    (h : ∀ y ∈ U, WeightNear l y s) : ZeroWeight l s := by
  refine ⟨fun i p => ?_,fun y hy => (h y hy).2.self_of_nhds⟩
  have he := (h p.val.val p.property).1
  rw [punctOn,punct,comap_comap,away,eventually_comap,eventually_nhdsWithin_iff] at he
  exact he.self_of_nhds p.val.property p rfl i

namespace BlockRead
open AlgebraicBlocks
variable (hD : SNC Y.π D) (hU : IsOpen U)
    (hm : ∀ j, ZeroWeight m (flatColumn j)) (hl : ∀ i, ZeroWeight l (flatColumn i))
    (hb : ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i => (hl i).near (hU.mem_nhds hy))))

include hD hU hl hb in
/-- Obtain ambient scalar functions, without choosing a chart shrinkage or
requiring the metric on the frame to be nondegenerate on the boundary. -/
theorem extend_weight_column {s : OffOn D U → Cn t} (hs : ZeroWeight l s) :
    ∃ g : Fin t → Y.ratPt → ℂ, (∀ i, ∀ y ∈ U, HolAt (g i) y) ∧
      ∀ p : OffOn D U, ∀ i, g i p.val.val = s p i := by
  classical
  obtain ⟨f,⟨hf,he⟩,-⟩ := (zeroWeight_iff_unique_flat_on hD hU hl hb hU (Set.Subset.refl U) s).mp hs
  let g (i : Fin t) (y : Y.ratPt) := if hy : y ∈ U then f ⟨y,hy⟩ i else (0 : ℂ)
  refine ⟨g, ?_, ?_⟩
  · intro i y hy
    let a (z : Y.ratPt) : U := if hz : z ∈ U then ⟨z,hz⟩ else ⟨y,hy⟩
    have ea : (id : Y.ratPt → Y.ratPt) =ᶠ[𝓝 y] fun z => (a z).val := by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp [a,hz]
    have ha : HolAt a y := regAt_subtype.mpr (regAt_id.congr ea)
    apply (regAt_pi.mp ((hf (a y)).comp ha) i).congr
    filter_upwards [hU.mem_nhds hy] with z hz
    simp [Function.comp_apply,a,hz,g]
  · intro p i
    simp only [g,dite_eq_left p.property]
    exact congrFun (congrFun he p) i

variable (A : Fin n → OffOn D U → Cn r →ₗ[ℂ] Cn t)
    (hA : ∀ k, ∀ y ∈ U, HiggsNear m l y (A k))

include hD hU hm hl hb hA in
/-- All logarithmic directions and all columns extend on the *same* chart. -/
theorem extend_weight_entries :
    ∃ a : Fin r → Fin t → Fin n → Y.ratPt → ℂ,
      (∀ j i k, ∀ y ∈ U, HolAt (a j i k) y) ∧
      ∀ p : OffOn D U, ∀ j i k, a j i k p.val.val = A k p (Pi.single j 1) i := by
  have hs (j : Fin r) (k : Fin n) : ZeroWeight l (fun p => A k p (Pi.single j 1)) :=
    zeroWeight_of_near fun y hy => (hA k y hy).apply hD.isClosed ((hm j).near (hU.mem_nhds hy))
  choose a ha he using fun j k => extend_weight_column hD hU hl hb (hs j k)
  exact ⟨fun j i k => a j k i, fun j i k => ha j k i, fun p j i k => he j k p i⟩


include hD hU hl in
/-- To obtain a basis of the target lattice, a pointwise dual with any
strictly subpolar bound suffices. No inverse at a crossing is required. -/
theorem weight_frame_of_dual
    (dual : ∀ y ∈ U, ∃ (a : Equation D y) (d : Fin t → OffOn D U → W →L[ℂ] ℂ),
      (∀ᶠ p in punctOn D y U, ∀ i j, d i p (l p (Pi.single j 1)) = if i = j then 1 else 0) ∧
      ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
        ‖d i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i => (hl i).near (hU.mem_nhds hy))) := by
  intro y hy
  obtain ⟨a,d,hd,hb⟩ := dual y hy
  refine ⟨weightMap_injective hD hU hy _ ?_,weightMap_surjective (d := d) hD hU hy a hl hd hb⟩
  filter_upwards with p
  have he : (fun i : Fin t => flatColumn i p) = ⇑(Pi.basisFun ℂ (Fin t)) := by
    funext i; rw [Pi.basisFun_apply]; rfl
  rw [he]; exact (Pi.basisFun ℂ (Fin t)).linearIndependent

variable {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

/-- The two frames and the metric data need only be compared to the period
map on the interior. The estimated matrices are indexed by dlog coordinates.
The chart dimension and the two ranks need not be constant across charts. -/
structure WeightChart (D : Set Y.X) (P B : ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (V W : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  U : Set Y.ratPt
  op : IsOpen U
  r : ℕ
  t : ℕ
  n : ℕ
  w : Fin n → Y.X.Raw
  locus : U ⊆ logFrameLocus D w
  u : Fin r → P.Raw
  v : Fin t → B.Raw
  ru : ∀ j, P.RegOn U (u j)
  rv : ∀ i, B.RegOn U (v i)
  bu : ∀ y ∈ U, ∃ b : Basis (Fin r) (𝓐 y) (P y), ∀ j, b j = u j y
  bv : ∀ y ∈ U, ∃ b : Basis (Fin t) (𝓐 y) (B y), ∀ i, b i = v i y
  m : OffOn D U → Cn r →ₗ[ℂ] V
  l : OffOn D U → Cn t →ₗ[ℂ] W
  hm : ∀ j, ZeroWeight m (flatColumn j)
  hl : ∀ i, ZeroWeight l (flatColumn i)
  hb : ∀ y, ∀ hy : y ∈ U, Function.Bijective (weightMap (fun i => (hl i).near (op.mem_nhds hy)))
  A : Fin n → OffOn D U → Cn r →ₗ[ℂ] Cn t
  growth : ∀ k, ∀ y ∈ U, HiggsNear m l y (A k)

namespace WeightChart
variable (C : WeightChart D P B V W)

def coeff : Fin C.r → Fin C.t → Fin C.n → Y.ratPt → ℂ :=
  (extend_weight_entries hD C.op C.hm C.hl C.hb C.A C.growth).choose

theorem hol : ∀ j i k, ∀ y ∈ C.U, HolAt (C.coeff hD j i k) y :=
  (extend_weight_entries hD C.op C.hm C.hl C.hb C.A C.growth).choose_spec.1

theorem coeff_apply (p : OffOn D C.U) (j i k) :
    C.coeff hD j i k p.val.val = C.A k p (Pi.single j 1) i :=
  (extend_weight_entries hD C.op C.hm C.hl C.hb C.A C.growth).choose_spec.2 p j i k

def matrix : LocalMatrix P (B.tensor Ω) :=
  logMatrix hD C.w C.v C.u (C.coeff hD) C.op C.locus C.rv C.ru C.bu (C.hol hD)

theorem entry (p : OffOn D C.U) (b : Basis (Fin C.t) (𝓐 p.val.val) (B p.val.val))
    (he : ∀ i, b i = C.v i p.val.val) (j : Fin C.r) (i k) :
    logEntry hD (C.locus p.property).2 b ((C.matrix hD).map p.val.val (C.u j p.val.val)) i k =
      C.A k p (Pi.single j 1) i := by
  rw [show (C.matrix hD).map p.val.val (C.u j p.val.val) = logColumn hD C.w C.v (C.coeff hD j) p.val.val
      from (C.matrix hD).map_v p.property j]
  exact (logEntry_logColumn hD C.w C.v (C.coeff hD j) (C.locus p.property).2 (fun _ => rfl)
    b he i k (C.hol hD j i k _ p.property)).trans (C.coeff_apply hD p j i k)

end WeightChart

#print axioms weight_frame_of_dual
#print axioms WeightChart.matrix
#print axioms WeightChart.entry

#print axioms zeroWeight_of_near
#print axioms extend_weight_column
#print axioms extend_weight_entries
end BlockRead
end Positive.Active.Deng
end
