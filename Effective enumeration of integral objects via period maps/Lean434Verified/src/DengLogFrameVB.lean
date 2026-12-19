import DengLocalMatrix

/-! # Regular logarithmic coframes and holomorphic matrix columns

The chart coordinates are fixed before shrinking. Their lifts to the divisorial
monoid are unique, so the same regular sections give the prescribed coframe at
*every* point of the chart, including when some branches become units. We work
in the actual analytified log cotangent sheaf, not just its complex fibres.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000

namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks

variable {Y : SchFT ℂ} {D : Set Y.X} {x : Y.ratPt} {n m t : ℕ}
  {z : Fin n → Y.X.Os x.val.support} (hD : SNC Y.π D) (w : Fin n → Y.X.Raw)
local notation "𝓐" => HolSheaf Y.ratPt
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

section Algebraic
variable {p : Y.X}

open scoped Classical in
/-- Outside the chart the raw section is immaterial. -/
def logBasisRaw (i : Fin n) : (logCotangent Y.π D).Raw := fun p ↦
  if c : IsLogChart Y.π D p (fun j ↦ w j p) then logChartBasis hD.nc c i else 0

theorem logBasisRaw_apply (c : IsLogChart Y.π D p (fun j ↦ w j p)) (i : Fin n) :
    logBasisRaw hD w i p = logChartBasis hD.nc c i := by
  rw [logBasisRaw, dite_eq_left c]

/-- The monoid representative produced at `p` and the one selected by the
chart at `q` coincide as soon as their images in the local ring agree. -/
theorem logBasisRaw_regAt (hw : ∀ j, Y.X.RegAt p (w j))
    (c : IsLogChart Y.π D p (fun j ↦ w j p)) (i : Fin n) :
    (logCotangent Y.π D).RegAt p (logBasisRaw hD w i) := by
  obtain ⟨a, ha, he⟩ := logCotangent.exists_log_raw hD.nc c
  have hr : Y.X.RegAt p (fun q ↦ logCotangent.α D q (a i q)) :=
    Y.X.regAt_𝒪.mp (PrelogSh.raw_regAt (ha i))
  apply (logCotangent.regAt_dlog Y.π D (ha i)).congr
  filter_upwards [c.eventually w hw hD.nc.isCartier,
    hr.eventuallyEq (hw i) (congrFun he i)] with q cq eq
  rw [logBasisRaw_apply hD w cq, logChartBasis_apply]
  exact congrArg (logCotangent.dlog Y.π D q)
    (Subtype.ext (eq.trans (logChartSection_eq hD.nc cq i).symm))

/-- No constant relative dimension hypothesis is needed. -/
theorem logCotangent_vb (hD : SNC Y.π D) : (logCotangent Y.π D).VB := by
  intro p
  obtain ⟨z, c⟩ := hD.exists_logChart p rfl
  choose w hw he using fun i ↦ Y.X.exists_regAt (z i)
  have cp : IsLogChart Y.π D p (fun j ↦ w j p) := by simp_rw [he]; exact c
  apply ModSh.FreeAt.vbAt (ι := Fin (Y.π.rdim p))
  refine ModSh.freeAt_iff_basis.mpr ⟨_, logBasisRaw_regAt hD w hw cp, ?_⟩
  filter_upwards [cp.eventually w hw hD.nc.isCartier] with q cq
  exact ⟨logChartBasis hD.nc cq, fun i ↦ (logBasisRaw_apply hD w cq i).symm⟩

end Algebraic

/-- Locus of a fixed tuple of regular representatives, including its unit coordinates. -/
def logFrameLocus (D : Set Y.X) (w : Fin n → Y.X.Raw) : Set Y.ratPt :=
  {y | (∀ i, Y.X.RegAt y.val.support (w i)) ∧
    IsLogChart Y.π D y.val.support (fun i ↦ w i y.val.support)}

include hD in
theorem isOpen_logFrameLocus : IsOpen (logFrameLocus D w) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  have ht : Tendsto (fun q : Y.ratPt ↦ q.val.support) (𝓝 y) (𝓝 y.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y
  exact ht.eventually ((eventually_all.mpr fun i ↦ (hy.1 i).eventually).and
    (hy.2.eventually w hy.1 hD.nc.isCartier))

theorem holIsoAt_logFrame (hx : x ∈ logFrameLocus D w) :
    HolIsoAt (fun y : Y.ratPt ↦ fun i ↦ y.val.eval (w i)) x :=
  hx.2.chart.holIsoAt_an (x := x) w hx.1

/-- Base change of the algebraic sections, not an independently chosen analytic basis. -/
def logCoframeRaw (i : Fin n) : (Ω).Raw :=
  ((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)).rawMap (logBasisRaw hD w i)

theorem logCoframeRaw_regOn (i : Fin n) :
    (Ω).RegOn (logFrameLocus D w) (logCoframeRaw hD w i) :=
  fun _ hy ↦ ((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)).regAt
    (logBasisRaw_regAt hD w hy.1 hy.2 i)

theorem logCoframeRaw_apply (c : IsLogChart Y.π D x.val.support (fun j ↦ w j x.val.support))
    (i : Fin n) : logCoframeRaw hD w i x = logCoframe hD c i := by
  rw [logCoframe, IsBC.basis_apply]
  exact congrArg (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) x)
    (logBasisRaw_apply hD w c i)

theorem logCoframeRaw_center (c : IsLogChart Y.π D x.val.support z)
    (he : ∀ i, w i x.val.support = z i) (i : Fin n) :
    logCoframeRaw hD w i x = logCoframe hD c i := by
  obtain rfl : (fun i ↦ w i x.val.support) = z := funext he
  exact logCoframeRaw_apply hD w c i

include hD in
theorem logCoframe_freeOn : (Ω).FreeOn (logFrameLocus D w) (Fin n) := by
  refine ModSh.freeOn_iff_basis.mpr ⟨_, logCoframeRaw_regOn hD w, fun y hy ↦ ?_⟩
  exact ⟨logCoframe hD hy.2, fun i ↦ (logCoframeRaw_apply hD w hy.2 i).symm⟩

/-- The prescribed chart extends to a genuine analytic chart on whose source the
same raw sections are the base changes of the algebraic chart bases pointwise. -/
theorem exists_logCoframe (c : IsLogChart Y.π D x.val.support z) :
    ∃ (w : Fin n → Y.X.Raw) (e : Analytic.Chart Y.ratPt (Cn n)) (v : Fin n → (Ω).Raw),
      x ∈ e.source ∧ (∀ i, w i x.val.support = z i) ∧
      (∀ y i, e y i = y.val.eval (w i)) ∧ e.source ⊆ logFrameLocus D w ∧
      (∀ i, (Ω).RegOn e.source (v i)) ∧ (∀ i, v i x = logCoframe hD c i) ∧
      ∀ y ∈ e.source, ∃ cy : IsLogChart Y.π D y.val.support (fun j ↦ w j y.val.support),
        ∀ i, v i y = ((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) y
          (logChartBasis hD.nc cy i) := by
  choose w hw he using fun i ↦ Y.X.exists_regAt (z i)
  have hx : x ∈ logFrameLocus D w := ⟨hw, by simp_rw [he]; exact c⟩
  obtain ⟨e, hx', hq, hu⟩ := (holIsoAt_logFrame w hx).exists_chart_subset
    ((isOpen_logFrameLocus hD w).mem_nhds hx)
  refine ⟨w, e, logCoframeRaw hD w, hx', he,
    fun y i ↦ congrFun (congrFun hq y) i, hu,
    fun i ↦ (logCoframeRaw_regOn hD w i).mono hu, logCoframeRaw_center hD w c he,
    fun y hy ↦ ⟨(hu hy).2, fun i ↦ ?_⟩⟩
  exact congrArg (((Y.π.anHolMap cxPt).unitMod (logCotangent Y.π D)) y)
    (logBasisRaw_apply hD w (hu hy).2 i)

theorem logPull_vb (hD : SNC Y.π D) : (Ω).VB := by
  intro x
  obtain ⟨z, c⟩ := hD.exists_logChart x.val.support rfl
  choose w hw he using fun i ↦ Y.X.exists_regAt (z i)
  have hx : x ∈ logFrameLocus D w := ⟨hw, by simp_rw [he]; exact c⟩
  exact ModSh.FreeAt.vbAt (ι := Fin (Y.π.rdim x.val.support))
    ⟨_, (isOpen_logFrameLocus hD w).mem_nhds hx, logCoframe_freeOn hD w⟩

variable {E F : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {U : Set Y.ratPt}
  (v : Fin t → E.Raw)

/-- The product indexing agrees with `logEntry`: bundle index first. -/
def logTensorRaw (j : Fin t × Fin n) : (E.tensor Ω).Raw :=
  fun y ↦ v j.1 y ⊗ₜ[𝓐 y] logCoframeRaw hD w j.2 y

theorem logTensorRaw_regOn (hu : U ⊆ logFrameLocus D w) (hv : ∀ i, E.RegOn U (v i))
    (j : Fin t × Fin n) : (E.tensor Ω).RegOn U (logTensorRaw hD w v j) :=
  ModSh.regOn_tmul (hv j.1) ((logCoframeRaw_regOn hD w j.2).mono hu)

theorem logTensorRaw_apply (c : IsLogChart Y.π D x.val.support z)
    (he : ∀ k, w k x.val.support = z k) (b : Basis (Fin t) (𝓐 x) (E x))
    (hb : ∀ i, b i = v i x) (j : Fin t × Fin n) :
    logTensorRaw hD w v j x = (b.tensorProduct (logCoframe hD c)) j := by
  obtain ⟨i, k⟩ := j
  rw [Basis.tensorProduct_apply, hb, ← logCoframeRaw_center hD w c he]
  rfl

/-- A chosen stalk basis extends on a single neighbourhood. Finite presentation
is sufficient and follows, in particular, from `VBAt` for an analytic block. -/
theorem exists_basis_near (hE : E.FPAt x) (b : Basis (Fin t) (𝓐 x) (E x)) :
    ∃ v : Fin t → E.Raw, (∀ i, b i = v i x) ∧ ∀ᶠ y in 𝓝 x,
      (∀ i, E.RegAt y (v i)) ∧ ∃ d : Basis (Fin t) (𝓐 y) (E y), ∀ i, d i = v i y := by
  choose v hv he using fun i ↦ E.exists_regAt (b i)
  exact ⟨v, fun i ↦ (he i).symm, (eventually_all.mpr fun i ↦ (hv i).eventually).and
    (hE.eventually_basis hv b (fun i ↦ (he i).symm))⟩

/-- Simultaneous extension of a given tensor basis, with no hypothesis about
local trivializations, constant rank or regularity of the logarithmic factors. -/
theorem exists_logTensorCoframe (c : IsLogChart Y.π D x.val.support z)
    (hE : E.FPAt x) (b : Basis (Fin t) (𝓐 x) (E x)) :
    ∃ (w : Fin n → Y.X.Raw) (v : Fin t → E.Raw) (U : Set Y.ratPt),
      IsOpen U ∧ x ∈ U ∧ (∀ k, w k x.val.support = z k) ∧
      (∀ i, E.RegOn U (v i)) ∧ (∀ i, b i = v i x) ∧
      (∀ j, (E.tensor Ω).RegOn U (logTensorRaw hD w v j)) ∧
      (∀ j, logTensorRaw hD w v j x = (b.tensorProduct (logCoframe hD c)) j) ∧
      ∀ y ∈ U, ∃ (hy : y ∈ logFrameLocus D w) (d : Basis (Fin t) (𝓐 y) (E y)),
        (∀ i, d i = v i y) ∧
        ∀ j, logTensorRaw hD w v j y = (d.tensorProduct (logCoframe hD hy.2)) j := by
  choose w hw he using fun i ↦ Y.X.exists_regAt (z i)
  have hx : x ∈ logFrameLocus D w := ⟨hw, by simp_rw [he]; exact c⟩
  obtain ⟨v, hb, hv⟩ := exists_basis_near hE b
  obtain ⟨U, hu, ho, hxU⟩ := mem_nhds_iff.mp
    (inter_mem ((isOpen_logFrameLocus hD w).mem_nhds hx) hv)
  have hr (i : Fin t) : E.RegOn U (v i) := fun _ hy ↦ (hu hy).2.1 i
  refine ⟨w, v, U, ho, hxU, he, hr, hb, logTensorRaw_regOn hD w v (fun _ hy ↦ (hu hy).1) hr,
    logTensorRaw_apply hD w v c he b hb, fun y hy ↦ ?_⟩
  obtain ⟨d, hd⟩ := (hu hy).2.2
  exact ⟨(hu hy).1, d, hd, logTensorRaw_apply hD w v (hu hy).1.2 (fun _ ↦ rfl) d hd⟩

section Columns
variable (a : Fin t → Fin n → Y.ratPt → ℂ)

/-- Synthesis uses the holomorphic germs, not the constant germs of the values. -/
def logColumn : (E.tensor Ω).Raw :=
  ∑ j : Fin t × Fin n, HolSheaf.germ (a j.1 j.2) • logTensorRaw hD w v j

theorem logColumn_regOn (hu : U ⊆ logFrameLocus D w) (hv : ∀ i, E.RegOn U (v i))
    (ha : ∀ i k, ∀ y ∈ U, HolAt (a i k) y) :
    (E.tensor Ω).RegOn U (logColumn hD w v a) := by
  apply (E.tensor Ω).regOn_sum
  intro j _ y hy
  exact (HolSheaf.regAt_germ (ha j.1 j.2 y hy)).smul (logTensorRaw_regOn hD w v hu hv j hy)

/-- The coordinates of the resulting tensor agree as germs, before taking residues. -/
theorem logColumn_repr (c : IsLogChart Y.π D x.val.support z)
    (he : ∀ k, w k x.val.support = z k) (b : Basis (Fin t) (𝓐 x) (E x))
    (hb : ∀ i, b i = v i x) (i : Fin t) (k : Fin n) :
    (b.tensorProduct (logCoframe hD c)).repr (logColumn hD w v a x) (i, k) =
      HolSheaf.germ (a i k) x := by
  simp only [logColumn, Finset.sum_apply, Pi.smul_apply', logTensorRaw_apply hD w v c he b hb]
  exact congrFun ((b.tensorProduct (logCoframe hD c)).repr_sum_self
    (fun j ↦ HolSheaf.germ (a j.1 j.2) x)) (i, k)

theorem logEntry_logColumn (c : IsLogChart Y.π D x.val.support z)
    (he : ∀ k, w k x.val.support = z k) (b : Basis (Fin t) (𝓐 x) (E x))
    (hb : ∀ i, b i = v i x) (i : Fin t) (k : Fin n) (ha : HolAt (a i k) x) :
    logEntry hD c b (logColumn hD w v a x) i k = a i k x := by
  rw [logEntry, logColumn_repr hD w v a c he b hb]
  exact value_holGerm ha

end Columns

section Arrows
variable (u : Fin m → F.Raw) (a : Fin m → Fin t → Fin n → Y.ratPt → ℂ)

/-- Make a local arrow for the existing `LocalMatrix.arrow` gluing API.
No target columns or regularity of a tensor-valued map are required as data. -/
def logMatrix (ho : IsOpen U) (hl : U ⊆ logFrameLocus D w)
    (hv : ∀ i, E.RegOn U (v i)) (hu : ∀ j, F.RegOn U (u j))
    (hg : ∀ y ∈ U, ∃ g : Basis (Fin m) (𝓐 y) (F y), ∀ j, g j = u j y)
    (ha : ∀ j i k, ∀ y ∈ U, HolAt (a j i k) y) : LocalMatrix F (E.tensor Ω) where
  U := U
  isOpen := ho
  n := m
  v := u
  hv := hu
  basis := hg
  col j := logColumn hD w v (a j)
  reg j := logColumn_regOn hD w v (a j) hl hv (ha j)

theorem logMatrix_map (ho : IsOpen U) (hl : U ⊆ logFrameLocus D w)
    (hv : ∀ i, E.RegOn U (v i)) (hu : ∀ j, F.RegOn U (u j))
    (hg : ∀ y ∈ U, ∃ g : Basis (Fin m) (𝓐 y) (F y), ∀ j, g j = u j y)
    (ha : ∀ j i k, ∀ y ∈ U, HolAt (a j i k) y) (hx : x ∈ U) (j : Fin m) :
    (logMatrix hD w v u a ho hl hv hu hg ha).map x (u j x) = logColumn hD w v (a j) x :=
  (logMatrix hD w v u a ho hl hv hu hg ha).map_v hx j

/-- From just the two prescribed stalk bases and scalar functions holomorphic
at the centre, obtain a regular local matrix on one common neighbourhood.
`logEntry` recovers the original functions even at the boundary. -/
theorem exists_logMatrix (c : IsLogChart Y.π D x.val.support z)
    (hF : F.FPAt x) (hE : E.FPAt x) (g : Basis (Fin m) (𝓐 x) (F x))
    (b : Basis (Fin t) (𝓐 x) (E x)) (ha : ∀ j i k, HolAt (a j i k) x) :
    ∃ (L : LocalMatrix F (E.tensor Ω)) (w : Fin n → Y.X.Raw)
        (u : Fin m → F.Raw) (v : Fin t → E.Raw),
      x ∈ L.U ∧ (∀ k, w k x.val.support = z k) ∧
      (∀ j, F.RegOn L.U (u j)) ∧ (∀ i, E.RegOn L.U (v i)) ∧
      (∀ j, g j = u j x) ∧ (∀ i, b i = v i x) ∧
      (∀ y ∈ L.U, ∀ j, L.map y (u j y) = logColumn hD w v (a j) y) ∧
      (∀ j i k, logEntry hD c b (L.map x (g j)) i k = a j i k x) ∧
      ∀ y ∈ L.U, ∃ (hy : y ∈ logFrameLocus D w)
          (gy : Basis (Fin m) (𝓐 y) (F y)) (dy : Basis (Fin t) (𝓐 y) (E y)),
        (∀ j, gy j = u j y) ∧ (∀ i, dy i = v i y) ∧
        ∀ j i k, logEntry hD hy.2 dy (L.map y (gy j)) i k = a j i k y := by
  obtain ⟨w, v, W, ho, hx, he, hv, hb, -, -, hd⟩ := exists_logTensorCoframe hD c hE b
  obtain ⟨u, hg, hu⟩ := exists_basis_near hF g
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j i k, HolAt (a j i k) y :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦
      (ha j i k).eventually
  obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) (hu.and hnear))
  have hUW : U ⊆ W := fun _ hy ↦ (hsub hy).1
  have hl : U ⊆ logFrameLocus D w := fun y hy ↦ (hd y (hUW hy)).choose
  have hv' (i : Fin t) : E.RegOn U (v i) := (hv i).mono hUW
  have hu' (j : Fin m) : F.RegOn U (u j) := fun _ hy ↦ (hsub hy).2.1.1 j
  have hg' (y : Y.ratPt) (hy : y ∈ U) := (hsub hy).2.1.2
  have ha' (j : Fin m) (i : Fin t) (k : Fin n) (y : Y.ratPt) (hy : y ∈ U) := (hsub hy).2.2 j i k
  let L := logMatrix hD w v u a hU hl hv' hu' hg' ha'
  have hL (y : Y.ratPt) (hy : y ∈ U) (j : Fin m) :
      L.map y (u j y) = logColumn hD w v (a j) y := L.map_v hy j
  refine ⟨L, w, u, v, hxU, he, hu', hv', hg, hb, hL, ?_, ?_⟩
  · intro j i k
    rw [hg, hL x hxU]
    exact logEntry_logColumn hD w v (a j) c he b hb i k (ha j i k)
  · intro y hy
    obtain ⟨gy, hgy⟩ := hg' y hy
    obtain ⟨hy', dy, hby, -⟩ := hd y (hUW hy)
    refine ⟨hy', gy, dy, hgy, hby, fun j i k ↦ ?_⟩
    rw [hgy, hL y hy]
    exact logEntry_logColumn hD w v (a j) hy'.2 (fun _ ↦ rfl) dy hby i k (ha' j i k y hy)

end Arrows

#print axioms logBasisRaw_apply
#print axioms logBasisRaw_regAt
#print axioms logCotangent_vb
#print axioms isOpen_logFrameLocus
#print axioms holIsoAt_logFrame
#print axioms logCoframeRaw_regOn
#print axioms logCoframeRaw_apply
#print axioms logCoframeRaw_center
#print axioms logCoframe_freeOn
#print axioms exists_logCoframe
#print axioms logPull_vb
#print axioms logTensorRaw_regOn
#print axioms logTensorRaw_apply
#print axioms exists_basis_near
#print axioms exists_logTensorCoframe
#print axioms logColumn_regOn
#print axioms logColumn_repr
#print axioms logEntry_logColumn
#print axioms logMatrix_map
#print axioms exists_logMatrix

end Positive.Active.Deng.BlockRead
end
