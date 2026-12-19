import DengAlgebraicBlocks

/-! # Finite line presentations from analytic fibre interpolation

The twist may depend on the point. Only the first cohomology of the
subsheaf vanishing in a single fibre is used; no algebraic model or
comparison map for a block is an input.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.AlgebraicBlocks
namespace FinitePresent

variable {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
  {M N : ModSh.{0,0,0} R}

/-- Only the target of the degree-zero connecting map needs to vanish. -/
theorem lift_sections (J : M.Sub) (h : Subsingleton (J.mod.H 1)) :
    Surjective J.mkQ.sections := by
  intro t
  have sur : Surjective (J.mkQ.H 0) :=
    Cx.surj_of_exact_zero (J.shortExact.les.right rfl) h
  obtain ⟨y,hy⟩ := sur (J.quotient.hZero t)
  obtain ⟨s,rfl⟩ := M.hZero.surjective y
  exact ⟨s,J.quotient.hZero.injective (by rwa [← J.mkQ.H_hZero])⟩

section Fibre
variable [T1Space X] [∀ x, IsLocalRing (R x)]

/-- The kernel of restriction to the residue fibre at `x` (not the kernel
of restriction to the entire stalk). -/
def vanishAt (M : ModSh.{0,0,0} R) (x : X) : M.Sub := by
  classical
  refine ⟨fun y => if y = x then IsLocalRing.maximalIdeal (R y) • ⊤ else ⊤, ?_⟩
  intro U s _ p t ht
  by_cases hp : p = x
  · subst p
    refine ⟨U,t,𝟙 _,rfl,?_⟩
    intro q z
    by_cases hq : q = x
    · subst q
      exact ht
    · rw [ite_eq_right hq]; exact Submodule.mem_top
  · let W : TopologicalSpace.Opens X := ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩
    refine ⟨U ⊓ W,⟨t.down,hp⟩,homOfLE inf_le_left,Subsingleton.elim ..,?_⟩
    intro q z
    rw [ite_eq_right (show q ≠ x from z.down.2)]
    exact Submodule.mem_top

@[simp] theorem vanishAt_self (M : ModSh.{0,0,0} R) (x : X) :
    vanishAt M x x = IsLocalRing.maximalIdeal (R x) • ⊤ := by
  classical
  exact ite_eq_left rfl

theorem vanishAt_other (M : ModSh.{0,0,0} R) {x y : X} (hy : y ≠ x) :
    vanishAt M x y = ⊤ := by
  classical
  exact ite_eq_right hy

/-- A germ of the quotient is global: use a local representative at `x`;
everywhere else its image is locally zero. -/
theorem interpolate (x : X) (h : Subsingleton ((vanishAt M x).mod.H 1)) (m : M x) :
    ∃ s : M.Sections, m - s x () ∈ IsLocalRing.maximalIdeal (R x) • (⊤ : Submodule (R x) (M x)) := by
  let J := vanishAt M x
  obtain ⟨s,hs,es⟩ := M.exists_regAt m
  have ht : J.quotient.sheets.Global (J.mkQ.rawMap s) := by
    apply Sheets.global_of_regAt
    intro y
    by_cases hy : y = x
    · subst y; exact J.mkQ.regAt hs
    refine (J.quotient.regAt_zero y).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({x} : Set X)ᶜ from hy)] with z hz
    symm
    apply (Submodule.Quotient.mk_eq_zero (J z)).mpr
    rw [show J z = ⊤ from vanishAt_other M hz]
    exact Submodule.mem_top
  obtain ⟨r,hr⟩ := lift_sections J h (Sheets.mkGlobal _ _ ht)
  refine ⟨r,?_⟩
  rw [← vanishAt_self M x, ← es]
  exact (Submodule.Quotient.eq (J x)).mp (congrArg (fun w => w x ()) hr.symm)

/-- Nakayama upgrades fibre interpolation to stalk generation. -/
theorem span_of_H1 (x : X) (hf : M.FTAt x) (h : Subsingleton ((vanishAt M x).mod.H 1)) :
    Submodule.span (R x) (Set.range fun s : M.Sections => s x ()) = ⊤ := by
  apply top_unique
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hf.finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (R x)) bot_ne_top).ge ?_
  intro m _
  obtain ⟨s,hs⟩ := interpolate x h m
  exact Submodule.mem_sup.mpr ⟨s x (),Submodule.subset_span ⟨s,rfl⟩,_,hs,add_sub_cancel ..⟩
end Fibre

/-- All columns coming from lines, with no common twisting line required. -/
abbrev Column (M : ModSh.{0,0,0} R) := Σ L : LineBundle R, L.toMod.Hom M

def value (x : X) (f : Column M) : M x := f.2 x (1 : R x)

def lineSpan (M : ModSh.{0,0,0} R) (x : X) : Submodule (R x) (M x) :=
  Submodule.span (R x) (Set.range (value (M := M) x))

theorem lineSpan_of_H1 [T1Space X] [∀ x, IsLocalRing (R x)] (hM : M.VB)
    (x : X) (L : LineBundle R) (h : Subsingleton ((vanishAt (M.twist L) x).mod.H 1)) :
    lineSpan M x = ⊤ := by
  refine top_unique ((span_of_H1 x ((hM.twist L).ft x) h).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨t,rfl⟩
  let s : M.Raw := fun y => t y ()
  have hs : M.TwRegOn (L⁻¹)⁻¹ Set.univ s := by
    rw [inv_inv]; exact fun y _ => t.isGlobal.regAt y
  exact ⟨⟨L⁻¹,ModSh.homOfLine s hs⟩,one_smul (R x) (s x)⟩

theorem lineSpan_of_generated {L : LineBundle R} (hg : (M.twist L).Generated) (x : X) :
    lineSpan M x = ⊤ := by
  refine top_unique ((hg x trivial).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨t,ht,rfl⟩
  have hs : M.TwRegOn (L⁻¹)⁻¹ Set.univ t := by rw [inv_inv]; exact ht
  exact ⟨⟨L⁻¹,ModSh.homOfLine t hs⟩,one_smul (R x) (t x)⟩

/-- Surjectivity persists locally although the columns have different
sources. A compactness argument then selects a single finite family. -/
theorem finite_columns [CompactSpace X] (hM : M.FT) (h : ∀ x, lineSpan M x = ⊤) :
    ∃ (n : ℕ) (K : Fin n → LineBundle R)
      (b : (ModSh.pi fun i => (K i).toMod).Hom M), ∀ x, Surjective (b x) := by
  classical
  let P (I : Finset (Column M)) (x : X) :=
    Submodule.span (R x) (value x '' (I : Set (Column M)))
  have loc (x : X) : ∃ I, ∀ᶠ y in 𝓝 x, P I y = ⊤ := by
    have hf : (lineSpan M x).FG := by rw [h]; exact (hM x).finite.fg_top
    obtain ⟨J,hJ,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
    rw [← Set.image_univ] at hJ
    obtain ⟨I, _, rfl⟩ := Finset.subset_set_image_iff.mp hJ
    rw [Finset.coe_image] at e
    have he : P I x = ⊤ := e.symm.trans (h x)
    refine ⟨I,(hM x).eventually_top (P I) he ?_⟩
    rintro _ ⟨f,hf',rfl⟩
    obtain ⟨s,hs,es⟩ := f.1.toMod.exists_regAt (1 : R x)
    refine ⟨_,f.2.regAt hs,congrArg (f.2 x) es,Eventually.of_forall fun y => ?_⟩
    change f.2 y (s y) ∈ P I y
    rw [← ModSh.lineCoeff_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f,hf',rfl⟩)
  let V (I : Finset (Column M)) := interior {x | P I x = ⊤}
  have mono : Monotone V := fun _ _ hij => interior_mono fun _ hx =>
    top_unique ((show _ = ⊤ from hx).ge.trans (Submodule.span_mono
      (Set.image_mono (Finset.coe_subset.mpr hij))))
  have cover : Set.univ ⊆ ⋃ I, V I := by
    intro x _
    obtain ⟨I,hI⟩ := loc x
    exact Set.mem_iUnion.mpr ⟨I,mem_interior_iff_mem_nhds.mpr hI⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_directed_cover V (fun _ => isOpen_interior)
    cover mono.directed_le
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let f (i : Fin n) : Column M := (e.symm i).val
  let K (i : Fin n) := (f i).1
  let g (i : Fin n) : (K i).toMod.Hom M := (f i).2
  refine ⟨n,K,ModSh.Hom.lsum g,fun x => LinearMap.range_eq_top.mp ?_⟩
  have he : P I x = ⊤ := interior_subset (s := {y | P I y = ⊤}) (hI (Set.mem_univ x))
  refine top_unique (he.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨w,hw,rfl⟩
  let i := e ⟨w,hw⟩
  have ew : f i = w := congrArg Subtype.val (e.symm_apply_apply ⟨w,hw⟩)
  refine ⟨ModSh.single (fun j => (K j).toMod) i x (1 : R x),?_⟩
  exact (congrArg (fun a => a.stalk x (1 : R x)) (ModSh.Hom.lsum_single g i)).trans
    (congrArg (value x) ew)

/-- Near each point, extend the split presentation of stalks. This does
not use coherence or any result about kernels of algebraic sheaves. -/
theorem kernel_ft (hM : M.VB) (hN : N.VB) (b : M.Hom N) (hb : ∀ x, Surjective (b x)) :
    b.ker.mod.FT := by
  intro x
  have := (hN x).free
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective (b x)
    (LinearMap.range_eq_top.mpr (hb x))
  let q : M x →ₗ[R x] M x := LinearMap.id - s.comp (b x)
  have hq (v : M x) : q v ∈ b.ker x := by
    change b x (v - s (b x v)) = 0
    rw [map_sub,show b x (s (b x v)) = b x v from DFunLike.congr_fun hs _,sub_self]
  obtain ⟨p,hp,ep⟩ := (hM.fp x).exists_homRegAt (N := b.ker.mod) (q.codRestrict _ hq)
  obtain ⟨t,ht,et⟩ := (hN.fp x).exists_homRegAt (N := M) s
  have he := (hM.ft x).eventually_eq ((b.ker.subtype.homRegAt x).comp hp)
    ((M.homRegAt_id x).sub (ht.comp (b.homRegAt x))) (by rw [ep]; simp only [Pi.sub_apply,et]; rfl)
  apply (hM.ft x).of_surjective hp
  filter_upwards [he] with y hy
  intro v
  refine ⟨v.val,b.ker.subtype_injective y ?_⟩
  have hh := DFunLike.congr_fun hy v.val
  change b.ker.subtype y (p y v.val) = v.val - t y (b y v.val) at hh
  rwa [show b y v.val = 0 from v.property,map_zero,sub_zero] at hh

section Determinant
open LineBundle

/-- A stalkwise coordinate on a line over a clopen set defines a line
on the whole space. Outside that set use the trivial line and zero map. -/
private theorem partial_line (U : Set X) (hU : IsClopen U)
    (h : ∀ x ∈ U, M.FreeAt x Unit) (d : ∀ y, M y →ₗ[R y] R y)
    (hd : ∀ y ∈ U, Bijective (d y)) (hz : ∀ y ∉ U, d y = 0) :
    ∃ D : LineBundle R, ∀ (x : X) (s : M.Raw), M.RegAt x s →
      D.RegAt x (fun y => d y (s y)) := by
  classical
  let e (y : X) : R y →ₗ[R y] M y :=
    if hy : y ∈ U then (LinearEquiv.ofBijective (d y) (hd y hy)).symm.toLinearMap else 0
  have ed (y : X) (hy : y ∈ U) (z : M y) : e y (d y z) = z := by
    simp only [e,dite_eq_left hy]; exact (LinearEquiv.ofBijective (d y) (hd y hy)).symm_apply_apply z
  have inj (y : X) (hy : y ∈ U) : Injective (e y) := by
    simp only [e,dite_eq_left hy]; exact (LinearEquiv.ofBijective (d y) (hd y hy)).symm.injective
  let P (x : X) (u : R.Rawˣ) := M.RegAt x (fun y => e y (u.val y))
  have test (x : X) (hx : x ∈ U) (u : R.Rawˣ) (hu : P x u) (t : R.Raw)
      (ht : M.RegAt x (fun y => e y (t y))) : R.RegAt x (↑(u⁻¹) * t) := by
    apply Sheets.regAt_reflect (f := fun y a => e y (a * u.val y)) (b := M.sheets)
    · intro z hz'
      exact (hz'.smul (show M.RegAt x _ from hu)).congr (Eventually.of_forall fun y =>
        (map_smul (e y) (z y) _).symm)
    · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      exact (inj y hy).comp (isUnit_apply u y).isRegular.right
    · change M.RegAt x (fun y => e y ((↑(u⁻¹) * t * u.val) y))
      rwa [mul_comm _ u.val,Units.mul_inv_cancel_left]
  let A : Atlas R := {
    Frame := fun x u => if x ∈ U then P x u else (1 : LineBundle R).RegAt x u.val
    eventually := by
      intro x u hu
      split at hu
      · rename_i hx
        filter_upwards [hU.isOpen.mem_nhds hx, Sheets.RegAt.eventually hu] with y hy hy'
        exact (ite_eq_left hy).symm ▸ hy'
      · rename_i hx
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx,hu.eventually] with y hy hy'
        rwa [ite_eq_right hy]
    cover := by
      intro x
      by_cases hx : x ∈ U
      · obtain ⟨g,hg,hb⟩ := (h x hx).unit
        let s : R.Raw := fun y => d y (g y (1 : R y))
        refine ⟨unitize s,?_⟩
        rw [ite_eq_left hx]
        refine (hg.regAt (R.regAt_one x)).congr ?_
        filter_upwards [hU.isOpen.mem_nhds hx,hb] with y hy hy'
        obtain ⟨a,ha⟩ := (hd y hy).2 1
        obtain ⟨b,rfl⟩ := hy'.2 a
        change R y at b
        have hs : IsUnit (s y) := by
          apply isUnit_iff_exists_inv'.mpr
          refine ⟨b,?_⟩
          change b • d y (g y (1 : R y)) = 1
          rw [← map_smul,← map_smul,show b • (1 : R y) = b from mul_one b]; exact ha
        rw [unitize_apply hs]; exact (ed y hy _).symm
      · exact ⟨1,by rw [ite_eq_right hx]; exact LineBundle.regAt_one R x⟩
    compat := by
      intro x u v hu hv
      by_cases hx : x ∈ U
      · rw [ite_eq_left hx] at hu hv
        exact test x hx u hu _ hv
      · rw [ite_eq_right hx] at hu hv
        exact hu.frame_iff.mp hv }
  refine ⟨A.line,fun x s hs => ?_⟩
  by_cases hx : x ∈ U
  · obtain ⟨u,hu⟩ := A.cover x
    apply (A.regAt_line hu).frame_iff.mpr
    change (if x ∈ U then P x u else _) at hu
    rw [ite_eq_left hx] at hu
    apply test x hx u hu
    refine hs.congr ?_
    filter_upwards [hU.isOpen.mem_nhds hx] with y hy using (ed y hy _).symm
  · refine (A.line.regAt_zero x).congr ?_
    filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hz y hy]; rfl

variable [∀ x, IsLocalRing (R x)]

/-- Determinants of `n` columns extended by zero off the rank-`n` locus.
No constant-rank or connectedness hypothesis is necessary. -/
private theorem volume_line (hM : M.VB) (n : ℕ) :
    ∃ (D : LineBundle R) (d : ∀ y, M.exterior n y →ₗ[R y] R y),
    (∀ x s, (M.exterior n).RegAt x s → D.RegAt x (fun y => d y (s y))) ∧
    (∀ x, Module.finrank (R x) (M x) = n →
      ∃ b : Module.Basis (Fin n) (R x) (M x), d x = (Wedge.volume b).toLinearMap) ∧
    ∀ x, Module.finrank (R x) (M x) ≠ n → d x = 0 := by
  classical
  let := fun x => (hM x).free
  let := fun x => (hM x).finite
  let U := {y : X | Module.finrank (R y) (M y) = n}
  have hc (x : X) : ∀ᶠ y in 𝓝 x, Module.finrank (R y) (M y) = Module.finrank (R x) (M x) := by
    filter_upwards [((hM.fp x).freeAt (Module.finBasis (R x) (M x))).eventually] with y hy
    obtain ⟨b⟩ := hy.exists_basis
    rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
  have hU : IsClopen U := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
      exact (hc x).mono fun y hy he => hx (hy.symm.trans he)
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      exact (hc x).mono fun y hy => hy.trans hx
  let b (x : X) (hx : x ∈ U) := Module.finBasisOfFinrankEq (R x) (M x) hx
  let d (x : X) : M.exterior n x →ₗ[R x] R x :=
    if hx : x ∈ U then (Wedge.volume (b x hx)).toLinearMap else 0
  have hd (x : X) (hx : x ∈ U) : Bijective (d x) := by
    simp only [d,dite_eq_left hx]; exact (Wedge.volume (b x hx)).bijective
  have hz (x : X) (hx : x ∉ U) : d x = 0 := dite_eq_right hx
  have ht (x : X) (hx : x ∈ U) : (M.exterior n).FreeAt x Unit := by
    let v := (Wedge.volume (b x hx)).symm
    exact ((hM.exterior n).fp x).freeAt ((Module.Basis.singleton Unit (R x)).map v)
  obtain ⟨D,hD⟩ := partial_line U hU ht d hd hz
  exact ⟨D,d,hD,fun x hx => ⟨b x hx,dite_eq_left (show x ∈ U from hx)⟩,hz⟩
end Determinant

section Minors
variable {n : ℕ}

/-- Cramer's identity without division, including degenerate columns. -/
private theorem cramer {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (e : Module.Basis (Fin n) A V) (w : Fin n → V) (v : V) :
    e.det w • v = ∑ i, e.det (update w i v) • w i := by
  apply e.equivFun.injective
  ext j
  have h := congrFun (Matrix.mulVec_cramer (e.toMatrix w) (e.equivFun v)) j
  simp only [Matrix.mulVec,dotProduct,Matrix.cramer_apply,Module.Basis.toMatrix_apply,
    Pi.smul_apply,Module.Basis.equivFun_apply] at h
  rw [map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,Module.Basis.det_apply]
  simp only [map_smul,Pi.smul_apply,Module.Basis.equivFun_apply,Module.Basis.det_apply,
    Module.Basis.toMatrix_update]
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

/-- A maximal minor of columns with different line sources is a section
of the corresponding tensor product. -/
private def minor (b : M.Hom N) (d : ∀ y, N.exterior n y →ₗ[R y] R y)
    (w : Fin n → Column M) : R.Raw :=
  fun y => d y (Wedge.wedge (R y) n (fun i => b y (value y (w i))))

private theorem minor_reg (b : M.Hom N) {D : LineBundle R}
    {d : ∀ y, N.exterior n y →ₗ[R y] R y}
    (hd : ∀ x s, (N.exterior n).RegAt x s → D.RegAt x (fun y => d y (s y)))
    (w : Fin n → Column M) (x : X) :
    ((∏ i, (w i).1)⁻¹ * D).RegAt x (minor b d w) := by
  choose u hu using fun i => (w i).1.exists_frame x
  have h : (∏ i, (w i).1).RegAt x (∏ i, u i).val := by
    rw [Units.coe_prod]; exact LineBundle.regAt_prod fun i _ => hu i
  rw [h.inv.line_mul_iff,inv_inv]
  have hv := N.regAt_wedge (n := n) (fun i => b.regAt ((w i).2.regAt (hu i)))
  refine (hd x _ hv).congr (Eventually.of_forall fun y => ?_)
  change d y (Wedge.wedge (R y) n (fun i => b y ((w i).2 y ((u i).val y)))) =
    ((∏ i, u i).val y) * minor b d w y
  simp only [← ModSh.lineCoeff_apply,map_smul,AlternatingMap.map_smul_univ,Units.coe_prod,
    Finset.prod_apply]
  rfl

private theorem replace_prod {G : Type*} [CommGroup G] (u : Fin n → G) (i : Fin n) (a : G) :
    (∏ j, update u i a j) * u i = (∏ j, u j) * a := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ i),mul_assoc,mul_comm a]
  have hp := Finset.prod_sdiff (f := u) (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
  rw [Finset.prod_singleton] at hp
  rw [hp]

private def relation (b : M.Hom N) (d : ∀ y, N.exterior n y →ₗ[R y] R y)
    (w : Fin n → Column M) (v : Column M) : M.Raw :=
  minor b d w • ModSh.lineCoeff v.2 -
    ∑ i, minor b d (update w i v) • ModSh.lineCoeff (w i).2

private theorem relation_reg (b : M.Hom N) {D : LineBundle R}
    {d : ∀ y, N.exterior n y →ₗ[R y] R y}
    (hd : ∀ x s, (N.exterior n).RegAt x s → D.RegAt x (fun y => d y (s y)))
    (w : Fin n → Column M) (v : Column M) :
    M.TwRegOn (((∏ i, (w i).1)⁻¹ * D) * v.1⁻¹) Set.univ (relation b d w v) := by
  intro x _
  refine Sheets.RegAt.sub (ModSh.TwRegAt.smul (ModSh.twRegOn_lineCoeff v.2 (Set.mem_univ x))
    (minor_reg b hd w x)) ?_
  refine Sheets.regAt_sum fun i _ => ?_
  have ht := ModSh.TwRegAt.smul (ModSh.twRegOn_lineCoeff (w i).2 (Set.mem_univ x))
    (minor_reg b hd (update w i v) x)
  have he : (∏ j, (update w i v j).1) * (w i).1 = (∏ j, (w j).1) * v.1 := by
    simpa only [← Function.comp_update,Function.comp_apply] using
      replace_prod (Sigma.fst ∘ w) i v.1
  rw [mul_right_comm,← mul_inv,he,mul_inv,mul_right_comm] at ht
  exact ht

/-- The projection multiplied by a maximal minor. Its coefficients are
polynomial, including where the chosen columns become dependent. -/
private def adjProjection {A B V : Type} [CommRing A] [AddCommGroup B] [Module A B]
    [AddCommGroup V] [Module A V] (b : B →ₗ[A] V) (e : Module.Basis (Fin n) A V)
    (w : Fin n → B) : B →ₗ[A] B :=
  e.det (b ∘ w) • LinearMap.id -
    ∑ i, ((LinearMap.proj i).comp ((e.toMatrix (b ∘ w)).cramer.comp
      (e.equivFun.toLinearMap.comp b))).smulRight (w i)

private theorem adjProjection_apply {A B V : Type} [CommRing A] [AddCommGroup B] [Module A B]
    [AddCommGroup V] [Module A V] (b : B →ₗ[A] V) (e : Module.Basis (Fin n) A V)
    (w : Fin n → B) (v : B) :
    adjProjection b e w v = e.det (b ∘ w) • v -
      ∑ i, e.det (update (b ∘ w) i (b v)) • w i := by
  simp only [adjProjection,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearEquiv.coe_coe,Matrix.cramer_apply,Module.Basis.equivFun_apply,Module.Basis.det_apply,
    Module.Basis.toMatrix_update]

private theorem relation_apply (b : M.Hom N) {d : ∀ y, N.exterior n y →ₗ[R y] R y}
    (w : Fin n → Column M) (v : Column M) (x : X)
    {e : Module.Basis (Fin n) (R x) (N x)} (he : d x = (Wedge.volume e).toLinearMap) :
    relation b d w v x = adjProjection (b x) e (value x ∘ w) (value x v) := by
  rw [adjProjection_apply]
  simp only [relation,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply',minor,he,
    LinearEquiv.coe_coe,Wedge.volume_wedge]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Function.comp_update,← Function.comp_update]; rfl

private theorem relation_zero (b : M.Hom N) {d : ∀ y, N.exterior n y →ₗ[R y] R y}
    (hd : ∀ x, (∃ e : Module.Basis (Fin n) (R x) (N x), d x = (Wedge.volume e).toLinearMap) ∨
      d x = 0) (w : Fin n → Column M) (v : Column M) (x : X) : b x (relation b d w v x) = 0 := by
  rcases hd x with ⟨e,he⟩ | he
  · rw [relation_apply b w v x he,adjProjection_apply,map_sub,map_smul,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr (cramer e (b x ∘ (value x ∘ w)) (b x (value x v)))
  · simp [relation,minor,he,Finset.sum_apply]

/-- Generation by arbitrary lines is inherited by the kernel of any
surjection onto a bundle. In particular, *no* vanishing theorem for a
syzygy sheaf is needed. -/
theorem kernel_lineSpan [∀ x, IsLocalRing (R x)] (hN : N.VB) (b : M.Hom N)
    (hb : ∀ x, Surjective (b x)) (hm : ∀ x, lineSpan M x = ⊤) (x : X) :
    lineSpan b.ker.mod x = ⊤ := by
  classical
  have := (hN x).free
  have := (hN x).finite
  have := (hN.fp x).finitePresentation
  have hs : Submodule.span (R x) (Set.range (b x ∘ value (M := M) x)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,show Submodule.span (R x)
      (Set.range (value (M := M) x)) = ⊤ from hm x,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (hb x)
  obtain ⟨ι,a,c,hc⟩ := Module.exists_basis_of_span_of_flat _ hs
  have := Module.Finite.finite_basis c
  obtain ⟨n,⟨j⟩⟩ := Finite.exists_equiv_fin ι
  let w := a ∘ j.symm
  let f := c.reindex j
  have hw : b x ∘ (value x ∘ w) = f := by
    funext i
    rw [show f i = c (j.symm i) from Module.Basis.reindex_apply ..,hc]; rfl
  have hr : Module.finrank (R x) (N x) = n := by rw [Module.finrank_eq_card_basis f,Fintype.card_fin]
  obtain ⟨D,d,hd,hvol,hz⟩ := volume_line hN n
  obtain ⟨e,he⟩ := hvol x hr
  let P := adjProjection (b x) e (value x ∘ w)
  let T := (lineSpan b.ker.mod x).map (b.ker.subtype x)
  have hPT : lineSpan M x ≤ T.comap P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,rfl⟩
    let L := (((∏ i, (w i).1)⁻¹ * D) * v.1⁻¹)⁻¹
    have reg : M.TwRegOn L⁻¹ Set.univ (relation b d w v) := by
      unfold L; rw [inv_inv]; exact relation_reg b hd w v
    let g := ModSh.homOfLine _ reg
    have hg (y : X) (t : L.toMod y) : g y t ∈ b.ker y := by
      change R y at t
      change b y (t • relation b d w v y) = 0
      rw [map_smul,relation_zero b (fun z => or_iff_not_imp_left.mpr fun h =>
        hz z (fun hz' => h (hvol z hz'))) w v y,smul_zero]
    let u : Column b.ker.mod := ⟨L,g.codRestrict _ hg⟩
    refine ⟨value x u,Submodule.subset_span ⟨u,rfl⟩,?_⟩
    change (1 : R x) • relation b d w v x = P (value x v)
    rw [one_smul]; exact relation_apply b w v x he
  rw [hm] at hPT
  apply top_unique
  intro t _
  have ht : P t.val ∈ T := hPT (Submodule.mem_top : t.val ∈ (⊤ : Submodule (R x) (M x)))
  have hPt : P t.val = e.det f • t.val := by
    unfold P adjProjection
    rw [hw,LinearMap.sub_apply,LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply,LinearMap.comp_apply,show b x t.val = 0 from t.property,
      map_zero,zero_smul,Finset.sum_const_zero,sub_zero]; rfl
  rw [hPt] at ht
  obtain ⟨z,hz',hz''⟩ := ht
  have hzv : z = e.det f • t := b.ker.subtype_injective x hz''
  rw [hzv] at hz'
  obtain ⟨r,hr'⟩ := isUnit_iff_exists_inv'.mp (e.isUnit_det f)
  simpa only [smul_smul,hr',one_smul] using (lineSpan b.ker.mod x).smul_mem r hz'
end Minors

/-- The standard columns span, even for a sum with no summands. -/
theorem lineSpan_pi {n : ℕ} (K : Fin n → LineBundle R) (x : X) :
    lineSpan (ModSh.pi fun i => (K i).toMod) x = ⊤ := by
  refine top_unique ((Pi.basisFun (R x) (Fin n)).span_eq.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨K i,ModSh.single (fun j => (K j).toMod) i⟩,?_⟩
  rw [Pi.basisFun_apply]; rfl

theorem lineSpan_quotient (b : M.Hom N) (hb : ∀ x, Surjective (b x))
    (hm : ∀ x, lineSpan M x = ⊤) (x : X) : lineSpan N x = ⊤ := by
  have hs : Submodule.span (R x) (Set.range (b x ∘ value (M := M) x)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,show Submodule.span (R x)
      (Set.range (value (M := M) x)) = ⊤ from hm x,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (hb x)
  refine top_unique (hs.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨v.1,b.comp v.2⟩,rfl⟩

variable {Y : SchFT ℂ} {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

section Compact
variable [IsProjective Y.π]
attribute [local instance] IsProjective.isProper

/-- A single epimorphism from a finite sum of holomorphic lines suffices:
construct its relation columns rather than postulating a second epimorphism. -/
theorem presentation_of_surjective (hF : F.VB) {k : ℕ} (K : Fin k → HolLine Y.ratPt)
    (b : (ModSh.pi fun i => (K i).toMod).Hom F) (hb : ∀ x, Surjective (b x)) :
    Nonempty (Presentation F) := by
  have : CompactSpace Y.ratPt := Y.π.compactSpace_an cxPt
  have hker := kernel_ft (ModSh.VB.pi fun i => (K i).vb) hF b hb
  obtain ⟨m,L,a,ha⟩ := finite_columns hker (kernel_lineSpan hF b hb (lineSpan_pi K))
  refine ⟨⟨m,k,L,K,b.ker.subtype.comp a,b,fun x => ?_,hb⟩⟩
  rw [LinearMap.exact_iff,ModSh.Hom.comp_stalk,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (ha x)),
    ← ModSh.Hom.range_stalk,ModSh.Sub.range_subtype,ModSh.Hom.ker_stalk]

/-- A criterion involving only the bundle itself, not a kernel or a
choice of relations. -/
theorem presentation_iff_lineSpan (hF : F.VB) :
    Nonempty (Presentation F) ↔ ∀ x, lineSpan F x = ⊤ := by
  have : CompactSpace Y.ratPt := Y.π.compactSpace_an cxPt
  constructor
  · rintro ⟨p⟩
    exact lineSpan_quotient p.b p.onto (lineSpan_pi p.K)
  · intro h
    obtain ⟨_,K,b,hb⟩ := finite_columns hF.ft h
    exact presentation_of_surjective hF K b hb

theorem presentation_of_generated (hF : F.VB) {L : HolLine Y.ratPt}
    (h : (F.twist L).Generated) : Nonempty (Presentation F) :=
  (presentation_iff_lineSpan hF).mpr (lineSpan_of_generated h)

/-- One twist per point suffices; no common exponent and no vanishing
for any bundle of relations. -/
theorem presentation_of_H1 (hF : F.VB)
    (h : ∀ x : Y.ratPt, ∃ L : HolLine Y.ratPt,
      Subsingleton ((vanishAt (F.twist L) x).mod.H 1)) : Nonempty (Presentation F) := by
  apply (presentation_iff_lineSpan hF).mpr
  intro x
  obtain ⟨L,hL⟩ := h x
  exact lineSpan_of_H1 hF x L hL

/-- Pointwise thresholds for high twists are allowed. The reference line
may be the analytification of any ample line; positivity is not needed
once the vanishing itself is supplied. -/
theorem presentation_of_eventually_H1 (hF : F.VB) (A : HolLine Y.ratPt)
    (h : ∀ x : Y.ratPt, ∀ᶠ m : ℕ in atTop,
      Subsingleton ((vanishAt (F.twist (A ^ m)) x).mod.H 1)) : Nonempty (Presentation F) := by
  apply presentation_of_H1 hF
  intro x
  obtain ⟨m,hm⟩ := (h x).exists
  exact ⟨A ^ m,hm⟩
end Compact
end FinitePresent

namespace AnalyticGrading
open FinitePresent
variable {Y : SchFT ℂ} [IsProjective Y.π] {D : Set Y.X} {l : ℕ}

/-- The original analytic inputs and a pointwise first-cohomology test on
lower blocks only. The top identification and *all* arrows are unchanged. -/
def ofH1 (P : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (vb : ∀ i : Fin (l+1), (P i.castSucc).VB)
    (h : ∀ (i : Fin (l+1)) (x : Y.ratPt), ∃ L : HolLine Y.ratPt,
      Subsingleton ((vanishAt ((P i.castSucc).twist L) x).mod.H 1))
    (top : HolLine Y.ratPt) (identify : top.toMod.Equiv (P (Fin.last (l+1))))
    (θ : ∀ i : Fin (l+1), LocalArrow (P i.succ)
      ((P i.castSucc).tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)))) :
    AnalyticGrading D l :=
  ⟨P,vb,fun i => presentation_of_H1 (vb i) (h i),top,identify,θ⟩
end AnalyticGrading

#print axioms FinitePresent.kernel_lineSpan
#print axioms FinitePresent.presentation_of_surjective
#print axioms FinitePresent.presentation_iff_lineSpan
#print axioms FinitePresent.presentation_of_generated
#print axioms FinitePresent.presentation_of_H1
#print axioms FinitePresent.presentation_of_eventually_H1
#print axioms AnalyticGrading.ofH1

end Positive.Active.Deng.AlgebraicBlocks
end
