import PMRunge42
import PMMontel42
import OAI.NumberTheory.Transcendence.Geo.QC.Cech

/-! # Finite nested charts and compact restriction domains for the Cartier argument

There is one finite ordered index set for all levels, with the smallest level
already covering the space.  Compact containment of intersections concerns
closures in the ambient space, not merely in the corresponding open chart.
No vanishing on multiple intersections is asserted.
-/

noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology TopologicalSpace
set_option autoImplicit false
namespace Positive.Nested42

variable {X : Type} [TopologicalSpace X]

/-- The level parameter increases outwards. Any finite initial segment can be
used, retaining the same ordered indices and the same refinement maps. -/
structure Cover (X : Type) [TopologicalSpace X] where
  size : ℕ
  U : ℕ → Fin size → Opens X
  bottom : (⨆ i, U 0 i) = ⊤
  step (m : ℕ) (i : Fin size) : closure (U m i : Set X) ⊆ U (m+1) i

namespace Cover
variable (C : Cover X) {m n : ℕ}

lemma mono (h : m ≤ n) (i : Fin C.size) : C.U m i ≤ C.U n i :=
  monotone_nat_of_le_succ (f := fun l => C.U l i)
    (fun l _ hx => C.step l i (subset_closure hx)) h

lemma nested (h : m < n) (i : Fin C.size) : closure (C.U m i : Set X) ⊆ C.U n i :=
  fun _ hx => C.mono h i (C.step m i hx)

lemma cover (n : ℕ) : (⨆ i, C.U n i) = ⊤ :=
  top_unique (C.bottom ▸ iSup_mono (C.mono (Nat.zero_le n)))

lemma covers (n : ℕ) (x : X) : ∃ i, x ∈ C.U n i :=
  Opens.mem_iSup.mp (by rw [C.cover n]; exact mem_univ x)

/-- A derived Čech augmentation is available at each level. This is the
*derived* comparison, not a Leray comparison for underived sections. -/
theorem derived (n : ℕ) (A : CxSh (TopSite X)) :
    (QC.Cech.derivedAug (C.U n) A).Qiso := QC.Cech.qiso_derivedAug _ A (C.cover n)

lemma pair (h : m < n) (i j : Fin C.size) :
    closure ((C.U m i : Set X) ∩ C.U m j) ⊆ (C.U n i : Set X) ∩ C.U n j :=
  fun _ hx => ⟨C.nested h i (closure_mono inter_subset_left hx),
    C.nested h j (closure_mono inter_subset_right hx)⟩

lemma triple (h : m < n) (i j k : Fin C.size) :
    closure ((C.U m i : Set X) ∩ C.U m j ∩ C.U m k) ⊆
      (C.U n i : Set X) ∩ C.U n j ∩ C.U n k :=
  fun _ hx => ⟨C.pair h i j (closure_mono inter_subset_left hx),
    C.nested h k (closure_mono inter_subset_right hx)⟩

lemma faceLe (h : m ≤ n) {s t : Finset (Fin C.size)} (ht : t ⊆ s) :
    QC.Cech.inter (C.U m) s ≤ QC.Cech.inter (C.U n) t := by
  intro x hx
  exact (QC.Cech.mem_inter _).mpr fun i hi => C.mono h i ((QC.Cech.mem_inter _).mp hx i (ht hi))

/-- Restriction may drop indices, so this also handles the individual faces
of a Čech simplex. This includes repeated indices via `Finset`. -/
lemma faces (h : m < n) {s t : Finset (Fin C.size)} (ht : t ⊆ s) :
    closure (QC.Cech.inter (C.U m) s : Set X) ⊆ QC.Cech.inter (C.U n) t := by
  intro x hx
  refine (QC.Cech.mem_inter _).mpr fun i hi => C.nested h i (closure_mono ?_ hx)
  exact fun _ hy => (QC.Cech.mem_inter _).mp hy i (ht hi)

lemma inter (h : m < n) (s : Finset (Fin C.size)) :
    closure (QC.Cech.inter (C.U m) s : Set X) ⊆ QC.Cech.inter (C.U n) s :=
  C.faces h (Finset.Subset.refl s)

end Cover

/-- A compact set in the *larger open subtype* containing the smaller domain.
This supplies a compact index domain for bounded restrictions / Montel. -/
theorem compactIn [CompactSpace X] {U V : Opens X} (h : closure (U : Set X) ⊆ V) :
    IsCompact (Subtype.val ⁻¹' closure (U : Set X) : Set V) := by
  have hr : closure (U : Set X) ⊆ range (Subtype.val : V → X) :=
    fun x hx => ⟨⟨x, h hx⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    ((image_preimage_eq_of_subset hr).symm ▸ isClosed_closure.isCompact)

/-- Relative closure is compact as well; no identification of the two closure
operators is needed. -/
theorem compactClosureIn [CompactSpace X] [T2Space X] {U V : Opens X}
    (h : closure (U : Set X) ⊆ V) :
    IsCompact (closure (Subtype.val ⁻¹' (U : Set X) : Set V)) :=
  (compactIn h).closure_of_subset (preimage_mono subset_closure)

namespace Cover
variable (C : Cover X) {m n : ℕ}

lemma compactPair [CompactSpace X] [T2Space X] (h : m < n) (i j : Fin C.size) :
    IsCompact (closure (Subtype.val ⁻¹' ((C.U m i : Set X) ∩ C.U m j) :
      Set ↥(C.U n i ⊓ C.U n j))) :=
  compactClosureIn (U := C.U m i ⊓ C.U m j) (V := C.U n i ⊓ C.U n j) (C.pair h i j)

lemma compactTriple [CompactSpace X] [T2Space X] (h : m < n) (i j k : Fin C.size) :
    IsCompact (closure (Subtype.val ⁻¹' ((C.U m i : Set X) ∩ C.U m j ∩ C.U m k) :
      Set ↥(C.U n i ⊓ C.U n j ⊓ C.U n k))) :=
  compactClosureIn (U := C.U m i ⊓ C.U m j ⊓ C.U m k)
    (V := C.U n i ⊓ C.U n j ⊓ C.U n k) (C.triple h i j k)

lemma compactFaces [CompactSpace X] [T2Space X] (h : m < n)
    {s t : Finset (Fin C.size)} (ht : t ⊆ s) :
    IsCompact (closure (Subtype.val ⁻¹' (QC.Cech.inter (C.U m) s : Set X) :
      Set (QC.Cech.inter (C.U n) t))) := compactClosureIn (C.faces h ht)

/-- Select indices once, at the innermost level. All data indexed by the
original family (e.g. frames or coordinate maps) can be retained through `a`. -/
theorem ofFamily [CompactSpace X] {ι : Type*} (V : ℕ → ι → Opens X)
    (hc : ∀ x : X, ∃ i, x ∈ V 0 i)
    (hs : ∀ m i, closure (V m i : Set X) ⊆ V (m+1) i) :
    ∃ (C : Cover X) (a : Fin C.size → ι), ∀ m i, C.U m i = V m (a i) := by
  classical
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover (fun i => (V 0 i : Set X))
    (fun i => (V 0 i).isOpen) (fun x _ => mem_iUnion.mpr (hc x))
  let a : Fin s.card → ι := fun i => s.equivFin.symm i
  have hb : (⨆ i, V 0 (a i)) = ⊤ := by
    refine top_unique ?_
    intro x _
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (h (mem_univ x))
    exact Opens.mem_iSup.mpr ⟨s.equivFin ⟨i,hi⟩, by simpa [a] using hx⟩
  exact ⟨⟨s.card, fun m i => V m (a i), hb, fun m i => hs m (a i)⟩, a, fun _ _ => rfl⟩

end Cover

section Local

open Metric Runge42
variable [Plots X] {d : ℕ}

/-- Restrict the *same* chart on the target side at each radius. -/
def disk (e : Chart X (Cn d)) (r : ℝ) : Chart X (Cn d) :=
  (e.symm.restr (ball 0 r)).symm

lemma disk_source (e : Chart X (Cn d)) (r : ℝ) :
    (disk e r).source = e.source ∩ e ⁻¹' ball 0 r := by
  simp only [disk, RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
    RegChart.symm_symm, isOpen_ball.interior_eq]

lemma disk_target (e : Chart X (Cn d)) {r : ℝ} (h : ball 0 r ⊆ e.target) :
    (disk e r).target = ball 0 r := by
  simp only [disk, RegChart.symm_target, RegChart.restr_source,
    RegChart.symm_source, isOpen_ball.interior_eq, inter_eq_self_of_subset_right h]

/-- The closed ball sits inside the original target. Its image under the
inverse chart is compact in the ambient space and hence closed there. -/
lemma disk_closure [T2Space X] (e : Chart X (Cn d)) {r s : ℝ} (hrs : r < s)
    (hs : ball 0 s ⊆ e.target) : closure (disk e r).source ⊆ (disk e s).source := by
  have h : closedBall 0 r ⊆ e.target := (closedBall_subset_ball hrs).trans hs
  have hc : IsCompact (e.symm '' closedBall 0 r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.regOn.continuousOn.mono h)
  rw [disk_source, disk_source]
  refine (closure_minimal ?_ hc.isClosed).trans ?_
  · exact fun x hx => ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨e.map_target (h hy), mem_preimage.mpr ?_⟩
    rw [e.right_inv (h hy)]
    exact closedBall_subset_ball hrs hy

/-- All levels use the same bundle frame and ambient chart; every level is
itself a Runge chart, not just an open subset of a Runge domain. -/
structure Patch (M : ModSh.{0,0,0} (HolSheaf X)) where
  dim : ℕ
  e : Chart X (Cn dim)
  J : Type
  finite : Finite J
  free : M.FreeOn e.source J
  r : ℕ → ℝ
  pos (n : ℕ) : 0 < r n
  strict : StrictMono r
  inside (n : ℕ) : ball 0 (r n) ⊆ e.target
  exhaust : e.target = ⋃ n, ball 0 (r n)

namespace Patch
variable {M : ModSh.{0,0,0} (HolSheaf X)} (P : Patch M)

abbrev chart (n : ℕ) := disk P.e (P.r n)
abbrev U (n : ℕ) : Opens X := (P.chart n).openSource

lemma sub (n : ℕ) : (P.U n : Set X) ⊆ P.e.source := by
  change (disk _ _).source ⊆ _
  rw [disk_source]; exact inter_subset_left

lemma step [T2Space X] (n : ℕ) : closure (P.U n : Set X) ⊆ P.U (n+1) :=
  disk_closure P.e (P.strict (Nat.lt_succ_self n)) (P.inside (n+1))

lemma outer [T2Space X] (n : ℕ) : closure (P.U n : Set X) ⊆ P.e.source :=
  (P.step n).trans (P.sub _)

lemma union : (⋃ n, (P.U n : Set X)) = P.e.source := by
  refine Subset.antisymm (iUnion_subset P.sub) fun x hx => ?_
  have hy := P.e.map_source hx
  rw [P.exhaust] at hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change x ∈ (disk _ _).source
  rw [disk_source]; exact ⟨hx,hn⟩

lemma frame (n : ℕ) : M.FreeOn (P.U n) P.J := P.free.mono (P.sub n)

lemma runge (n : ℕ) : Nonempty (RungeExhaustion (P.chart n).target) := by
  rw [chart, disk_target _ (P.inside n)]
  exact hasRunge_ball _ (P.pos n)

lemma acyclic (n : ℕ) : M.AcyclicOn ((TopSite X).yon (P.U n)) := by
  let _ := P.finite
  exact acyclicOn_runge (P.chart n) (P.runge n).some (P.frame n)

/-- `W` can be any prescribed neighborhood. The closed-disk conditions
follow from the target identity and the strictly increasing radii. -/
theorem atPoint {x : X} {W : Set X} (hd : HasDim x d) (hf : M.VBAt x) (hW : W ∈ 𝓝 x) :
    ∃ P : Patch M, x ∈ P.U 0 ∧ P.e.source ⊆ W := by
  obtain ⟨J, hJ, V, hV, hfree⟩ := hf
  obtain ⟨e, hx, he, hz, ⟨R,hR,ht⟩, _⟩ := exists_runge_chart hd (inter_mem hW hV)
  obtain ⟨r,hr,hb,hl⟩ := exists_seq_strictMono_tendsto' hR
  have hi (n : ℕ) : ball 0 (r n) ⊆ e.target := by
    rw [ht]; exact ball_subset_ball (hb n).2.le
  have hex : e.target = ⋃ n, ball 0 (r n) := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset hi)
    rw [ht, mem_ball] at hy
    obtain ⟨n, hn⟩ := (hl.eventually_const_lt hy).exists
    exact mem_iUnion.mpr ⟨n, mem_ball.mpr hn⟩
  refine ⟨⟨d, e, J, hJ, hfree.mono (he.trans inter_subset_right), r,
    fun n => (hb n).1, hr, hi, hex⟩, ?_, he.trans inter_subset_left⟩
  change x ∈ (disk e (r 0)).source
  rw [disk_source, mem_inter_iff, mem_preimage, hz]
  exact ⟨hx, mem_ball_self (hb 0).1⟩

end Patch
end Local
section Global
variable [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}

/-- A finite tower with one analytic trivialization domain for each index. -/
structure Atlas (M : ModSh.{0,0,0} (HolSheaf X)) extends Cover X where
  patch : Fin size → Patch M
  agree (n : ℕ) (i : Fin size) : U n i = (patch i).U n

namespace Atlas
variable (A : Atlas M)

lemma sub (n : ℕ) (i : Fin A.size) : (A.U n i : Set X) ⊆ (A.patch i).e.source := by
  rw [A.agree]; exact (A.patch i).sub n

lemma outer (n : ℕ) (i : Fin A.size) :
    closure (A.U n i : Set X) ⊆ (A.patch i).e.source :=
  (A.step n i).trans (A.sub _ i)

lemma frame (n : ℕ) (i : Fin A.size) : M.FreeOn (A.U n i) (A.patch i).J := by
  rw [A.agree]; exact (A.patch i).frame n

lemma acyclic (n : ℕ) (i : Fin A.size) : M.AcyclicOn ((TopSite X).yon (A.U n i)) := by
  rw [A.agree]; exact (A.patch i).acyclic n

lemma runge (n : ℕ) (i : Fin A.size) :
    ∃ e : Chart X (Cn (A.patch i).dim), e.openSource = A.U n i ∧
      Nonempty (RungeExhaustion e.target) :=
  ⟨(A.patch i).chart n, (A.agree n i).symm, (A.patch i).runge n⟩

/-- On a face one may use any one of the incident frames *past* the closure. -/
lemma frameOnFace (n : ℕ) {s : Finset (Fin A.size)} {i : Fin A.size} (hi : i ∈ s) :
    M.FreeOn (QC.Cech.inter (A.U n) s) (A.patch i).J :=
  (A.frame n i).mono (fun _ hx => (QC.Cech.mem_inter _).mp hx i hi)

lemma closureInChart (n : ℕ) {s : Finset (Fin A.size)} {i : Fin A.size} (hi : i ∈ s) :
    closure (QC.Cech.inter (A.U n) s : Set X) ⊆ (A.patch i).e.source := by
  refine (closure_mono ?_).trans ((A.step n i).trans (A.sub (n+1) i))
  exact fun _ hx => (QC.Cech.mem_inter _).mp hx i hi

variable [CompactSpace X] [T2Space X]

/-- A given open cover may be arbitrarily large. The resulting finite
subordination works simultaneously at *all* levels and on their closures. -/
theorem subordinate [CManifold X] (hf : M.VB) {ι : Type*} (W : ι → Opens X)
    (hc : ∀ x : X, ∃ i, x ∈ W i) :
    ∃ (A : Atlas M) (a : Fin A.size → ι), ∀ i, (A.patch i).e.source ⊆ W (a i) := by
  choose b hb using hc
  choose P hp hW using fun x : X =>
    Patch.atPoint (hasDim_cdim x) (hf x) ((W (b x)).isOpen.mem_nhds (hb x))
  obtain ⟨C,a,he⟩ := Cover.ofFamily (fun n x => (P x).U n)
    (fun x => ⟨x, hp x⟩) (fun n x => (P x).step n)
  exact ⟨⟨C, fun i => P (a i), he⟩, b ∘ a, fun i => hW (a i)⟩

/-- Separate families of analytic charts and trivializations suffice. No
vanishing or Runge condition is required of either input: the internal
centered polydisks supply the Runge exhaustions themselves. -/
theorem ofCharts {ι κ : Type*} {d : ι → ℕ} (e : ∀ i, Chart X (Cn (d i)))
    (hc : ∀ x : X, ∃ i, x ∈ (e i).source)
    (V : κ → Opens X) (hv : ∀ x : X, ∃ j, x ∈ V j)
    (hf : ∀ j, ∃ J : Type, Finite J ∧ M.FreeOn (V j) J) :
    ∃ (A : Atlas M) (a : Fin A.size → ι) (b : Fin A.size → κ),
      ∀ i, (A.patch i).e.source ⊆ (e (a i)).source ∩ V (b i) := by
  have : CManifold X := ⟨fun x => by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨d i,e i,hi⟩⟩
  have hF : M.VB := by
    intro x
    obtain ⟨j,hj⟩ := hv x
    obtain ⟨J, hJ, hV⟩ := hf j
    exact ⟨J,hJ,V j,(V j).isOpen.mem_nhds hj,hV⟩
  let W : ι × κ → Opens X := fun p => (e p.1).openSource ⊓ V p.2
  have hW (x : X) : ∃ p, x ∈ W p := by
    obtain ⟨i,hi⟩ := hc x
    obtain ⟨j,hj⟩ := hv x
    exact ⟨(i,j),hi,hj⟩
  obtain ⟨A,a,ha⟩ := subordinate hF W hW
  exact ⟨A,Prod.fst ∘ a,Prod.snd ∘ a,ha⟩

/-- The application takes the original vector bundle, not a finite-H¹
hypothesis, an algebraization, or an assumed acyclic cover. -/
theorem ofVB [CManifold X] (hf : M.VB) : Nonempty (Atlas M) := by
  obtain ⟨A,_⟩ := subordinate hf (fun _ : Unit => ⊤) (fun x => ⟨(),mem_univ x⟩)
  exact ⟨A⟩

end Atlas
end Global
section Restrictions
open CartanPerturbation
variable [Plots X] {U V : Opens X}

/-- The inclusion in a larger open is holomorphic in the actual plots model. -/
lemma holInclusion (h : U ≤ V) (x : U) : HolAt (Opens.inclusion h) x :=
  regAt_subtype.mpr regAt_subtype_val

/-- Compactness on the coordinate functions, with an ambient closure check
as its only input besides the compact-manifold hypotheses. -/
theorem compactRestriction [CManifold X] [CompactSpace X]
    (h : closure (U : Set X) ⊆ V) :
    IsCompactOperator (BH.pull (holInclusion (U := U) (V := V) (subset_closure.trans h))) :=
  BH.compact_pull _ (compactIn h) (fun x => subset_closure x.property)

namespace Cover
variable [CManifold X] [CompactSpace X] (C : Cover X) {m n : ℕ}

/-- Compact restriction from a larger-domain face to a smaller-domain
simplex. In particular the two faces of a 1-simplex can be used separately. -/
lemma compactFaceRestriction (h : m < n) {s t : Finset (Fin C.size)} (ht : t ⊆ s) :
    IsCompactOperator (BH.pull (holInclusion (C.faceLe h.le ht))) :=
  compactRestriction (C.faces h ht)

/-- Usable directly with cochains indexed by ordered pairs, including
repetitions and empty intersections. -/
lemma compactPairRestriction (h : m < n) (i j : Fin C.size) :
    IsCompactOperator (BH.pull (holInclusion (inf_le_inf (C.mono h.le i) (C.mono h.le j)))) :=
  compactRestriction (U := C.U m i ⊓ C.U m j) (V := C.U n i ⊓ C.U n j) (C.pair h i j)

lemma compactTripleRestriction (h : m < n) (i j k : Fin C.size) :
    IsCompactOperator (BH.pull (holInclusion
      (inf_le_inf (inf_le_inf (C.mono h.le i) (C.mono h.le j)) (C.mono h.le k)))) :=
  compactRestriction (U := C.U m i ⊓ C.U m j ⊓ C.U m k)
    (V := C.U n i ⊓ C.U n j ⊓ C.U n k) (C.triple h i j k)

end Cover
end Restrictions

open Runge42 in
/-- At each level one can fix a simultaneous linear primitive on each
individual chart *before* choosing the class. No continuity is claimed. -/
theorem Atlas.linearPrimitives [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
    (A : Atlas M) (n : ℕ) :
    letI := M.scalar (HolSheaf X).holScalar
    let V := fun i => (TopSite X).yon (A.U n i)
    ∃ L : ∀ i, (differential M.ab (V i) 1).ker →ₗ[ℂ] M.ab.Cell (V i) 0,
      ∀ i z, M.ab.δ (V i) 0 (L i z) = z.val := by
  let _ := M.scalar (HolSheaf X).holScalar
  exact Classical.axiomOfChoice fun i =>
    exists_linearPrimitive M.ab ((TopSite X).yon (A.U n i)) (A.acyclic n i)

end Positive.Nested42
