import TestKltGeometry44Euler

/-! # Restriction of homogeneous polynomials to the reduced closed fibre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.QC OAI.NumberTheory.Transcendence.ModSh
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Twists
open Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1200000
namespace Positive.TheoremSix.KltDescent
namespace Euler
variable {J : Type} [Finite J]
local notation "α" => planeSections ℂ J
local notation "T" => twistLine ℂ J
variable {Y : Scheme.{0}} (j : Y ⟶ Plane.space ℂ J) [IsClosedImmersion j]

private lemma structure_fp (X : Scheme.{0}) : X.𝒪.self.FP := LineBundle.fp (1 : X.Line)

omit [Finite J] in
private lemma onto (y : ↥(Plane.space ℂ J)) : Function.Surjective (j.map𝒪.toMod.transpose y) := by
  have b := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod Y.𝒪.self)
  by_cases hy : y ∈ range j
  · obtain ⟨x,rfl⟩ := hy
    intro a
    obtain ⟨z,hz⟩ := j.stalkMap_surjective x (j.map𝒪.counitMod Y.𝒪.self x a)
    refine ⟨z,(b.1 x).1 ?_⟩
    rw [ModSh.Map.counitMod_transpose]
    exact hz
  · exact fun z ↦ ⟨0,(b.2 y hy).elim _ _⟩

private lemma eventual_surj : ∀ᶠ n : ℕ in atTop,
    Function.Surjective (j.map𝒪.toMod.transpose.twist (T^n)).sections := by
  have := Plane.locally_noetherian ℂ J
  let u := j.map𝒪.toMod.transpose
  have e := u.shortExact_ker (onto j)
  have h := FP.ker u (structure_fp _) ((structure_fp Y).pushMod j).qc
  filter_upwards [vanishing_space h] with n hn
  have a : ShortExact (u.ker.subtype.twist (T^n)) (u.twist (T^n)) := ⟨e.inj,e.exact,e.surj⟩
  exact a.surjective_sections hn

private lemma exists_poly [Nonempty J] (n : ℕ)
    (s : ((Plane.space ℂ J).𝒪.self.twist (T^n)).Sections) :
    ∃ p : MvPolynomial.homogeneousSubmodule J ℂ n, ∀ x u, s x u = PSpace.poly p.val x := by
  let W := T^n
  have h (L : (Plane.space ℂ J).Line) (hL : L = T ^ (n : ℤ)) (z : L.toMod.Sections) :
      ∃ p : MvPolynomial.homogeneousSubmodule J ℂ n, ∀ x u, z x u = PSpace.poly p.val x := by
    subst L
    obtain ⟨p,rfl⟩ := ((Plane.twist_cohom ℂ J).poly Nat.card_pos n).2 z
    exact ⟨p,fun x u => rfl⟩
  exact h (W*1) (by rw [mul_one,zpow_natCast]) s

open MvPolynomial
variable {S : Type}
private def coneEval (v : S → J → ℂ) :=
  aeval (R := ℂ) (fun i : J => fun y : S × ℂ => y.2 * v y.1 i)

omit [Finite J] in
private lemma cone_map (v : S → J → ℂ) (n : ℕ) :
    (homogeneousSubmodule J ℂ n).map (coneEval v).toLinearMap = coneSeries v ^ n := by
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span,← Set.range_comp]
  simp [coneEval,Function.comp_def,coneSeries]

private lemma detects (π : Y ⟶ Sp ℂ) [LocallyOfFiniteType π] [AlgebraicGeometry.IsReduced Y]
    {L : Y.Line} {s : Y.Raw} (hs : L.Reg s)
    (hz : ∀ x : Y.pt ℂ, π.pt x = Sp.pt (RingHom.id ℂ) → x.hom.rawMap s = 0) : s = 0 := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have hbot : Y.unitOpen s = ⊥ := by
    by_contra h
    have ne : (↑(Y.unitOpen s) : Set Y).Nonempty := by
      by_contra e
      exact h (TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp e))
    obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints ne
      (Y.unitOpen s).isOpen.isLocallyClosed
    let a : Y.pt ℂ := ⟨pointOfClosedPoint π x hc⟩
    have he : π.pt a = Sp.pt (RingHom.id ℂ) := Scheme.pt.ext (by
      rw [Scheme.pt.hom_pt,Sp.hom_pt,Sp.map_id]; exact pointOfClosedPoint_comp ..)
    have hz' := congrFun (hz a he) (IsLocalRing.closedPoint ℂ)
    have hu := (a.hom.isUnit_rawMap s (IsLocalRing.closedPoint ℂ)).mpr
      (Scheme.isUnit_of_mem_unitOpen (show pointOfClosedPoint π x hc (IsLocalRing.closedPoint ℂ) ∈ Y.unitOpen s from by
        rw [pointOfClosedPoint_apply]; exact hx))
    rw [hz'] at hu
    change IsUnit (0 : (Sp ℂ).Os _) at hu
    exact not_isUnit_zero hu
  funext x
  obtain ⟨u,hu⟩ := L.exists_frame x
  have hr := hu.frame_iff'.mp (hs x)
  obtain ⟨V,hx,hv⟩ := hr.exists_regOn
  have h0 := hv.unitOpen_eq
  rw [Y.unitOpen_mul,hbot,inf_bot_eq,inf_bot_eq] at h0
  have he := eq_zero_of_basicOpen_eq_bot _ h0.symm
  have g := hv.germOs_sectionOf x hx
  rw [he,map_zero,Pi.mul_apply] at g
  exact (LineBundle.isUnit_apply (u⁻¹) x).mul_right_eq_zero.mp g.symm

omit [Finite J] in
private def restrictPoly (n : ℕ) :
    letI := Module.compHom ((j.map𝒪.pushMod Y.𝒪.self).twist (T^n)).Sections α
    homogeneousSubmodule J ℂ n →ₗ[ℂ] ((j.map𝒪.pushMod Y.𝒪.self).twist (T^n)).Sections :=
  let W := (Plane.space ℂ J).𝒪.self.twist (T^n)
  let u := j.map𝒪.toMod.transpose.twist (T^n)
  letI := Module.compHom W.Sections α
  letI := Module.compHom ((j.map𝒪.pushMod Y.𝒪.self).twist (T^n)).Sections α
  let F : homogeneousSubmodule J ℂ n →ₗ[ℂ] W.Sections :=
    { toFun p := LineBundle.sectionOfReg (T^n*1) (PSpace.poly p.val) (by
        rw [mul_one]; exact PSpace.reg_poly p.property)
      map_add' p q := by ext x; exact congrFun (map_add PSpace.poly p.val q.val) x
      map_smul' a p := by
        ext x
        change PSpace.poly (a • p.val) x = (prod.fst : Plane.space ℂ J ⟶ Sp ℂ).spCoord a x * PSpace.poly p.val x
        rw [smul_eq_C_mul,map_mul,PSpace.poly_C]; rfl }
  { toFun p := u.sections (F p)
    map_add' p q := by rw [map_add,map_add]
    map_smul' a p := by
      rw [map_smul]
      exact map_smul u.sections (α a) (F p) }

private lemma surj_poly [Nonempty J] : ∀ᶠ n : ℕ in atTop,
    Function.Surjective (restrictPoly j n) := by
  filter_upwards [eventual_surj j] with n hn
  intro t
  obtain ⟨s,rfl⟩ := hn t
  obtain ⟨p,hp⟩ := exists_poly n s
  refine ⟨p,?_⟩
  ext x u
  change j.map𝒪.toMod.transpose x (PSpace.poly p.val x) = j.map𝒪.toMod.transpose x (s x u)
  rw [hp]

omit [Finite J] in
private lemma restrict_zero {n : ℕ} (p : homogeneousSubmodule J ℂ n) :
    restrictPoly j n p = 0 ↔ j.rawMap (PSpace.poly p.val) = 0 := by
  have b := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod Y.𝒪.self)
  constructor
  · intro h
    funext x
    have hx : j.map𝒪.toMod.transpose (j x) (PSpace.poly p.val (j x)) = 0 :=
      congrArg (fun s => s (j x) ()) h
    apply_fun j.map𝒪.counitMod Y.𝒪.self x at hx
    rw [ModSh.Map.counitMod_transpose,map_zero] at hx
    exact hx
  · intro h
    ext y u
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      change j.map𝒪.toMod.transpose (j x) (PSpace.poly p.val (j x)) = 0
      apply (b.1 x).1
      rw [ModSh.Map.counitMod_transpose,map_zero]
      exact congrFun h x
    · exact (b.2 y hy).elim _ _

local notation "s₀" => Sp.pt (RingHom.id ℂ)

omit [Finite J] [IsClosedImmersion j] in
private lemma at_rep {n : ℕ} (p : homogeneousSubmodule J ℂ n) (x : Y.pt ℂ)
    (hx : (j ≫ prod.fst).pt x = s₀) {v : J → ℂ} (hv : PSpace.Rep ((j ≫ prod.snd).pt x) v) :
    x.hom.rawMap (j.rawMap (PSpace.poly p.val)) = 0 ↔ eval v p.val = 0 := by
  rw [Scheme.pt.pt_comp] at hx hv
  have h := PSpace.Rep.rawMap_poly_eq_zero_iff (x := j.pt x) hv p.property
  rw [hx,Sp.toRingHom_pt,Scheme.pt.hom_pt,Scheme.Hom.comp_rawMap] at h
  exact h

omit [Finite J] in
private lemma cone_eval_at (v : S → J → ℂ) {n : ℕ} (p : homogeneousSubmodule J ℂ n) (s : S) (c : ℂ) :
    (coneEval v p.val) (s,c) = c^n * eval (v s) p.val := by
  let w := fun i : J => fun y : S × ℂ => y.2 * v y.1 i
  change Pi.evalAlgHom ℂ (fun _ : S × ℂ => ℂ) (s,c) (aeval w p.val) = _
  rw [MvPolynomial.comp_aeval_apply,aeval_eq_eval]
  exact PSpace.hom_eval_scale p.property (eval (fun i => c * v s i)) (eval (v s)) c
    (by simp) (by simp)

variable [AlgebraicGeometry.IsReduced Y] [LocallyOfFiniteType (j ≫ prod.fst)]

omit [Finite J] in
private lemma eq_kernel (v : S → J → ℂ)
    (covers : ∀ x : Y.pt ℂ, (j ≫ prod.fst).pt x = s₀ → ∃ s, PSpace.Rep ((j ≫ prod.snd).pt x) (v s))
    (inside : ∀ s, ∃ x : Y.pt ℂ, (j ≫ prod.fst).pt x = s₀ ∧ PSpace.Rep ((j ≫ prod.snd).pt x) (v s))
    (n : ℕ) :
    letI := Module.compHom ((j.map𝒪.pushMod Y.𝒪.self).twist (T^n)).Sections α
    LinearMap.ker (restrictPoly j n) =
      LinearMap.ker ((coneEval v).toLinearMap.domRestrict (homogeneousSubmodule J ℂ n)) := by
  let := Module.compHom ((j.map𝒪.pushMod Y.𝒪.self).twist (T^n)).Sections α
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_ker,restrict_zero]
  change _ ↔ coneEval v p.val = 0
  constructor
  · intro h
    funext ⟨s,c⟩
    obtain ⟨x,hx,hv⟩ := inside s
    rw [cone_eval_at,(at_rep j p x hx hv).mp (by rw [h,map_zero]),mul_zero]; rfl
  · intro h
    apply detects (j ≫ prod.fst) (LineBundle.Reg.pull j (PSpace.reg_poly p.property))
    intro x hx
    obtain ⟨s,hv⟩ := covers x hx
    apply (at_rep j p x hx hv).mpr
    have he := congrFun h (s,1)
    simpa only [cone_eval_at,one_pow,one_mul,Pi.zero_apply] using he

private lemma hilbert_eq [Nonempty J] (v : S → J → ℂ)
    (covers : ∀ x : Y.pt ℂ, (j ≫ prod.fst).pt x = s₀ → ∃ s, PSpace.Rep ((j ≫ prod.snd).pt x) (v s))
    (inside : ∀ s, ∃ x : Y.pt ℂ, (j ≫ prod.fst).pt x = s₀ ∧ PSpace.Rep ((j ≫ prod.snd).pt x) (v s)) :
    ∀ᶠ n : ℕ in atTop,
      let W := (j.map𝒪.pushMod Y.𝒪.self).twist (T^n)
      letI := Module.compHom W.Sections α
      finrank ℂ W.Sections = finrank ℂ ↥(coneSeries v ^ n) := by
  filter_upwards [surj_poly j] with n hn
  let W := (j.map𝒪.pushMod Y.𝒪.self).twist (T^n)
  let := Module.compHom W.Sections α
  let u := (coneEval v).toLinearMap.domRestrict (homogeneousSubmodule J ℂ n)
  have a := (LinearMap.quotKerEquivOfSurjective (restrictPoly j n) hn).finrank_eq
  have b := u.quotKerEquivRange.finrank_eq
  rw [eq_kernel j v covers inside] at a
  unfold u at b
  rw [LinearMap.range_domRestrict,cone_map] at b
  exact a.symm.trans b

open Positive.PathGeneration.AtlasReduction KltFixed.Cone
open private fibre_closed fibre_points from TestKltGeometry44
open private extrapolate from SixKltFixed

/-- From the high-degree coordinate ring of one scheme fibre to the actual
coherent Euler characteristic of **its reduction**. -/
theorem fibre_chi {B Z : Scheme.{0}} (u : B ⟶ Z) [IsProper u] (t : Z.pt ℂ)
    (k : B ⟶ PSpace J) [IsClosedImmersion (prod.lift u k)]
    (v : {z : B.pt ℂ // u.pt z = t} → J → ℂ)
    (rep : ∀ s, PSpace.Rep (k.pt s.val) (v s)) (l : ℕ)
    (tail : ∀ᶠ n : ℕ in atTop, l ∣ finrank ℂ ↥(coneSeries v ^ n))
    [Nonempty ↥(red (pullback u t.hom))] :
    let F := pullback u t.hom
    let j := ι F ≫ prod.lift (pullback.snd u t.hom) (pullback.fst u t.hom ≫ k)
    IsClosedImmersion j ∧ ∃ z : ℤ, chi (j.map𝒪.pushMod (red F).𝒪.self) = l * (z : ℚ) := by
  let F := pullback u t.hom
  let π := pullback.snd u t.hom
  let i := pullback.fst u t.hom
  let j := ι F ≫ prod.lift π (i ≫ k)
  have := fibre_closed u t k
  have cl : IsClosedImmersion j := inferInstance
  have eπ : j ≫ prod.fst = ι F ≫ π := by simp [j]
  have ek : j ≫ prod.snd = ι F ≫ i ≫ k := by simp [j]
  have : LocallyOfFiniteType (j ≫ prod.fst) := by rw [eπ]; infer_instance
  have : Nonempty J := by
    obtain ⟨a,_⟩ := PSpace.exists_mem_relChart (Sp ℂ) (j (Classical.arbitrary (red F)))
    exact ⟨a⟩
  have covers (x : (red F).pt ℂ) (hx : (j ≫ prod.fst).pt x = s₀) :
      ∃ s, PSpace.Rep ((j ≫ prod.snd).pt x) (v s) := by
    rw [eπ,Scheme.pt.pt_comp] at hx
    rw [ek,Scheme.pt.pt_comp]
    obtain ⟨a,ha,hk⟩ := (fibre_points u t k ((i ≫ k).pt ((ι F).pt x))).mpr ⟨_,hx,rfl⟩
    exact ⟨⟨a,ha⟩,hk ▸ rep ⟨a,ha⟩⟩
  have inside (s : {z : B.pt ℂ // u.pt z = t}) :
      ∃ x : (red F).pt ℂ, (j ≫ prod.fst).pt x = s₀ ∧ PSpace.Rep ((j ≫ prod.snd).pt x) (v s) := by
    obtain ⟨a,hπ,hk⟩ := (fibre_points u t k (k.pt s.val)).mp ⟨_,s.property,rfl⟩
    obtain ⟨b,hb⟩ := Positive.PathGeneration.AtlasReduction.exists_lift a.hom
    let x : (red F).pt ℂ := ⟨b⟩
    have hx : (ι F).pt x = a := Scheme.pt.ext hb
    refine ⟨x,?_,?_⟩
    · rw [eπ,Scheme.pt.pt_comp,hx]; exact hπ
    · rw [ek,Scheme.pt.pt_comp,hx,hk]; exact rep s
  have := Plane.locally_noetherian ℂ J
  obtain ⟨H,h0,hH⟩ := polynomial ((structure_fp (red F)).pushMod j)
  have hd : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, H.eval (n : ℚ) = l * (z : ℚ) := by
    filter_upwards [hH,hilbert_eq j v covers inside,tail] with n hn he hn'
    obtain ⟨q,hq⟩ := hn'
    refine ⟨q,?_⟩
    rw [hn,he,hq]; push_cast; rfl
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  obtain ⟨z,hz⟩ := extrapolate l (H.natDegree+1) (fun x ↦ H.eval x)
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)) N hN 0
  rw [Nat.cast_zero,h0] at hz
  exact ⟨cl,z,hz⟩

#print axioms fibre_chi
end Euler
end Positive.TheoremSix.KltDescent
