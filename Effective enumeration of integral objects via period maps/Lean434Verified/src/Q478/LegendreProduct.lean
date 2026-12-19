import Q478.LegendreExample
import Q478.BranchCoord
import Q478.BranchDeriv

/-!
# Section 7. Products of marked elliptic periods

We use the product of upper half-planes modulo independent integral changes of
marking and permutations of the factors. This is a pure weight-one product
period domain. No decomposition theorem for the full Siegel quotient is used.
The maps are given on ambient complex coordinates and restricted to the
indicated loci. For a singular locus, an analytic lift means a germ extending
in the ambient coordinates. The obstruction already holds on a smooth disc.
-/
noncomputable section
open Filter Topology Set UpperHalfPlane Matrix.SpecialLinearGroup ModularForm EisensteinSeries
open scoped UpperHalfPlane MatrixGroups Manifold
open Q478.Hodge.HodgeGrading

namespace Q478.Twelve.LegendreProduct
open LegendrePeriod WeightOne

variable {n : ℕ}

/-! ## Independent markings and unordered products -/

def reindex (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Fin n → 𝒮ℒ) where
  toFun σ :=
    { toFun := fun g i ↦ g (σ.symm i)
      invFun := fun g i ↦ g (σ i)
      left_inv := by intro g; funext i; simp
      right_inv := by intro g; funext i; simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext g i; rfl
  map_mul' := by intro σ τ; ext g i; rfl

abbrev Γ (n : ℕ) := SemidirectProduct (Fin n → 𝒮ℒ) (Equiv.Perm (Fin n)) (reindex n)
abbrev Domain (n : ℕ) := Fin n → ℍ

theorem countable_Γ (n : ℕ) : Countable (Γ n) := by
  let _ : Countable 𝒮ℒ := countable_group
  exact (SemidirectProduct.equivProd (φ := reindex n)).injective.countable

instance : MulAction (Γ n) (Domain n) where
  smul γ z i := γ.left i • z (γ.right.symm i)
  one_smul z := by funext i; exact one_smul 𝒮ℒ (z i)
  mul_smul γ δ z := by
    funext i
    exact mul_smul (γ.left i) (δ.left (γ.right.symm i)) (z (δ.right.symm (γ.right.symm i)))

abbrev Target (n : ℕ) := Quotient (MulAction.orbitRel (Γ n) (Domain n))

def project (z : Domain n) : Target n := Quotient.mk _ z

theorem project_eq_iff {z w : Domain n} : project z = project w ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, modularJ (z i) = modularJ (w (σ i)) := by
  rw [project,project,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ,rfl⟩
    exact ⟨γ.right.symm,fun i ↦ modularJ_smul (γ.left i) _⟩
  · rintro ⟨σ,h⟩
    choose g hg using fun i ↦ modularJ_eq_iff.mp (h i)
    exact ⟨⟨g,σ.symm⟩,funext hg⟩

/-- Independent choices of representatives do not affect the quotient point. -/
def coarse (j : Fin n → ℂ) : Target n :=
  project (fun i ↦ (modularJ_surjective (j i)).choose)

theorem coarse_eq_project_iff {j : Fin n → ℂ} {z : Domain n} : coarse j = project z ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, j i = modularJ (z (σ i)) := by
  simp only [coarse,project_eq_iff,Exists.choose_spec (modularJ_surjective _)]

theorem coarse_eq_iff {j k : Fin n → ℂ} : coarse j = coarse k ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, j i = k (σ i) := by
  simp only [coarse,project_eq_iff,Exists.choose_spec (modularJ_surjective _)]

theorem coarse_modularJ (z : Domain n) : coarse (fun i ↦ modularJ (z i)) = project z :=
  coarse_eq_project_iff.mpr ⟨1,fun _ ↦ rfl⟩

theorem continuous_coarse (n : ℕ) : Continuous (coarse (n := n)) := by
  let f : Domain n → Fin n → ℂ := fun z i ↦ modularJ (z i)
  have ho : IsOpenMap f := IsOpenMap.piMap (f := fun _ : Fin n ↦ modularJ)
    (fun _ ↦ isOpenMap_modularJ) (Eventually.of_forall fun _ ↦ modularJ_surjective)
  have hc : Continuous f := continuous_pi fun i ↦ continuous_modularJ.comp (continuous_apply i)
  have hs : Function.Surjective f := by
    intro j
    choose z hz using fun i ↦ modularJ_surjective (j i)
    exact ⟨z,funext hz⟩
  rw [(ho.isQuotientMap hc hs).continuous_iff,show coarse ∘ f = project from funext coarse_modularJ]
  exact continuous_quotient_mk'

def Valid (t : ℂ) := t ≠ 0 ∧ t ≠ 1

def productPeriod (t : Fin n → ℂ) := coarse (fun i ↦ Branch.legendreJ (t i))

theorem product_fibers (q : Target n) :
    {t : Fin n → ℂ | (∀ i, Valid (t i)) ∧ productPeriod t = q}.Finite := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  let S := ⋃ i, legendreFiber (modularJ (z i))
  have hS : S.Finite := finite_iUnion fun i ↦ legendreFiber_finite _
  refine (Set.Finite.pi' (t := fun _ : Fin n ↦ S) (fun _ ↦ hS)).subset ?_
  rintro t ⟨ht,h⟩ i
  obtain ⟨σ,hσ⟩ := coarse_eq_project_iff.mp h
  exact mem_iUnion.mpr ⟨σ i,(ht i).1,(ht i).2,hσ i⟩

/-! ## The direct sum filtration and lifts on multivariable germs -/

section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def flags (l : E → Domain n) (x : E) (p : ℤ) : Submodule ℂ (Fin n → V) :=
  if p ≤ 0 then ⊤ else if p = 1 then Submodule.pi univ (fun i ↦ line (l x i)) else ⊥

theorem horizontal_flags (l : E → Domain n) (x : E) : HorizontalAt (flags l) x := by
  intro u p s _ hs
  by_cases hp : p ≤ 1
  · simp [flags,sub_nonpos.mpr hp]
  have he : s =ᶠ[𝓝 x] fun _ ↦ (0 : Fin n → V) := by
    filter_upwards [hs] with y hy
    simpa [flags,show ¬ p ≤ 0 by omega,show p ≠ 1 by omega] using hy
  rw [he.fderiv_eq]
  simp

def AnalyticLift (l : E → Domain n) (x : E) :=
  ∀ i, AnalyticAt ℂ (fun y ↦ (l y i : ℂ)) x

theorem sections_flags {l : E → Domain n} {x : E} (h : AnalyticLift l x) :
    HasSectionsAt (flags l) x := by
  intro p v hv
  by_cases i : p ≤ 0
  · exact ⟨fun _ ↦ v,analyticAt_const,Eventually.of_forall (by simp [flags,i]),rfl⟩
  by_cases j : p = 1
  · subst p
    simp only [flags,i,ite_false,ite_true,Submodule.mem_pi,mem_univ,forall_const,
      line,Submodule.mem_span_singleton] at hv
    choose c hc using hv
    refine ⟨fun y k ↦ c k • vector (l y k),?_,Eventually.of_forall (fun y ↦ ?_),funext hc⟩
    · apply AnalyticAt.pi
      intro k
      have hc' : AnalyticAt ℂ (fun _ : E ↦ c k) x := analyticAt_const
      have ho : AnalyticAt ℂ (fun _ : E ↦ (1 : ℂ)) x := analyticAt_const
      exact hc'.smul ((h k).prod ho)
    · simp [flags,Submodule.mem_pi,line,Submodule.mem_span_singleton]
  · simp [flags,i,j] at hv
    subst v
    exact ⟨fun _ ↦ 0,analyticAt_const,Eventually.of_forall (by simp),rfl⟩

/-- We only ask for the quotient equation on the indicated analytic subspace. -/
def LiftAt (S : Set E) (f : E → Target n) (x : E) :=
  ∃ l : E → Domain n, AnalyticLift l x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = project (l y)

/-- The section and transversality conditions hold in every ambient direction. -/
def HorizontalLiftAt (S : Set E) (f : E → Target n) (x : E) :=
  ∃ l : E → Domain n, ∀ᶠ y in 𝓝 x, AnalyticLift l y ∧
    (∀ i, Polarized (line (l y i))) ∧ HasSectionsAt (flags l) y ∧ HorizontalAt (flags l) y ∧
    (y ∈ S → f y = project (l y))

theorem horizontalLiftAt_iff {S : Set E} {f : E → Target n} {x : E} :
    HorizontalLiftAt S f x ↔ LiftAt S f x := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,h.self_of_nhds.1,h.mono fun _ hy ↦ hy.2.2.2.2⟩
  · rintro ⟨l,ha,he⟩
    have h : ∀ᶠ y in 𝓝 x, AnalyticLift l y :=
      eventually_all.mpr fun i ↦ (ha i).eventually_analyticAt
    refine ⟨l,?_⟩
    filter_upwards [h,he] with y hy ey
    exact ⟨hy,fun _ ↦ polarized _,sections_flags hy,horizontal_flags _ _,ey⟩

theorem local_product {S : Set E} {f : E → Target n} {x : E} (t : E → Fin n → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (fun y ↦ t y i) x) (hv : ∀ i, Valid (t x i))
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y = productPeriod (t y)) : HorizontalLiftAt S f x := by
  choose C hC using fun i ↦ exists_chart (hv i).1 (hv i).2
  apply horizontalLiftAt_iff.mpr
  refine ⟨fun y i ↦ (C i).lift (t y i),fun i ↦
    ((C i).analytic _ (hC i)).comp (f := fun y ↦ t y i) (ha i),?_⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i, t y i ∈ (C i).domain :=
    eventually_all.mpr fun i ↦ (ha i).continuousAt.eventually
      ((C i).isOpen_domain.eventually_mem (hC i))
  filter_upwards [h,he] with y hy ey hS
  rw [ey hS]
  exact coarse_eq_project_iff.mpr ⟨1,fun i ↦ ((C i).equation _ (hy i)).symm⟩

end Local

/-! ## The obstruction at s = 1/4, allowing arbitrary permutations and repetitions -/

def branchJ (s : ℂ) := 256 * (1 - s)^3 / s^2

theorem branchJ_param (t : ℂ) : branchJ (t * (1 - t)) = Branch.legendreJ t :=
  (Branch.legendreJ_descends t).symm

private theorem ramification (z : ℍ) :
    E₆ z ^ 2 = (modularJ z - 1728) * discriminant z := by
  rw [modularJ,sub_mul,div_mul_cancel₀ _ (discriminant_ne_zero _),
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- At *any* point over 1728 the identity E₆² = (j − 1728)Δ forces ramification.
Even matching the moving invariant on a set accumulating at 1/4 is impossible. -/
theorem no_frequent_branch {l : ℂ → ℍ} (hl : AnalyticAt ℂ (fun s ↦ (l s : ℂ)) (1/4)) :
    ¬ ∃ᶠ s in 𝓝[≠] (1/4 : ℂ), branchJ s = modularJ (l s) := by
  intro h
  let b (s : ℂ) := E₆ (l s)
  let d (s : ℂ) := discriminant (l s)
  have hb : AnalyticAt ℂ b (1/4) := by
    have ha := (UpperHalfPlane.mdifferentiable_iff.mp E₆.holo').analyticOnNhd
      isOpen_upperHalfPlaneSet _ (l (1/4)).im_pos
    simpa only [Function.comp_def,ofComplex_apply,b] using! ha.comp (f := fun s ↦ (l s : ℂ)) hl
  have hd : AnalyticAt ℂ d (1/4) := by
    have ha := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd
      isOpen_upperHalfPlaneSet _ (l (1/4)).im_pos
    simpa only [Function.comp_def,ofComplex_apply,d] using! ha.comp (f := fun s ↦ (l s : ℂ)) hl
  have hj : AnalyticAt ℂ branchJ (1/4) := by
    unfold branchJ
    fun_prop (disch := norm_num)
  have he : (fun s ↦ b s ^ 2) =ᶠ[𝓝 (1/4 : ℂ)] fun s ↦ (branchJ s - 1728) * d s := by
    apply ((hb.fun_pow 2).frequently_eq_iff_eventually_eq
      ((hj.fun_sub (analyticAt_const (v := (1728 : ℂ)))).fun_mul hd)).mp
    exact h.mono fun s hs ↦ by rw [hs]; exact ramification _
  have hj₀ : branchJ (1/4) = 1728 := by norm_num [branchJ]
  have hb₀ : b (1/4) = 0 := by
    have he₀ := he.self_of_nhds
    dsimp only at he₀
    rw [hj₀,sub_self,zero_mul] at he₀
    exact sq_eq_zero_iff.mp he₀
  have hr : HasDerivAt branchJ (-20736) (1/4) := Branch.branch_deriv
  have e := (hb.differentiableAt.hasDerivAt.pow 2).unique
    (((hr.sub_const 1728).fun_mul hd.differentiableAt.hasDerivAt).congr_of_eventuallyEq he)
  have hd₀ : d (1/4) ≠ 0 := discriminant_ne_zero _
  norm_num [hb₀,hj₀,hd₀] at e

/-- A disc with one branched invariant has no lift to the product domain, even
if the other coordinates vary and the matching permutations vary pointwise. -/
theorem no_disc_lift {f : ℂ → Target n} (i : Fin n)
    (hf : ∀ᶠ s in 𝓝 (1/4 : ℂ), ∃ j : Fin n → ℂ, f s = coarse j ∧ j i = branchJ s) :
    ¬ LiftAt univ f (1/4) := by
  rintro ⟨l,ha,he⟩
  have h : ∀ᶠ s in 𝓝 (1/4 : ℂ), ∃ k, branchJ s = modularJ (l s k) := by
    filter_upwards [hf,he] with s hs es
    obtain ⟨j,hj,hi⟩ := hs
    obtain ⟨σ,hσ⟩ := coarse_eq_project_iff.mp (hj.symm.trans (es (mem_univ _)))
    exact ⟨σ i,hi.symm.trans (hσ i)⟩
  obtain ⟨k,hk⟩ := frequently_exists.mp
    (h.filter_mono (show 𝓝[≠] (1/4 : ℂ) ≤ 𝓝 (1/4) from nhdsWithin_le_nhds)).frequently
  exact no_frequent_branch (l := fun s ↦ l s k) (ha k) hk

theorem no_lift_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {f : E → Target n} (i : Fin n) (path : ℂ → E)
    (ha : AnalyticAt ℂ path (1/4)) (hs : ∀ᶠ s in 𝓝 (1/4 : ℂ), path s ∈ S)
    (hf : ∀ᶠ s in 𝓝 (1/4 : ℂ), ∃ j : Fin n → ℂ, f (path s) = coarse j ∧ j i = branchJ s) :
    ¬ LiftAt S f (path (1/4)) := by
  rintro ⟨l,hl,he⟩
  apply no_disc_lift (f := f ∘ path) i hf
  refine ⟨l ∘ path,fun k ↦ (hl k).comp ha,?_⟩
  filter_upwards [hs,ha.continuousAt.eventually he] with s h e _
  exact e h

/-! ## The surface and its normalization -/

private theorem exists_param (s : ℂ) : ∃ t : ℂ, t * (1-t) = s := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4*s) (by decide : 0 < 2)
  exact ⟨_,(Branch.surfaceChartInverse two_ne_zero hw).1⟩

private theorem valid_iff (t : ℂ) : Valid t ↔ t * (1 - t) ≠ 0 := by
  rw [Valid,mul_ne_zero_iff,sub_ne_zero]
  exact and_congr_right fun _ ↦ ne_comm

private theorem analytic_branch {s : ℂ} (h : s ≠ 0) : AnalyticAt ℂ branchJ s := by
  unfold branchJ
  fun_prop (disch := exact pow_ne_zero _ h)

private theorem analytic_j {t : ℂ} (h : Valid t) : AnalyticAt ℂ Branch.legendreJ t := by
  rw [show (Branch.legendreJ : ℂ → ℂ) = branchJ ∘ (fun t ↦ t * (1-t)) from
    funext fun t ↦ (branchJ_param t).symm]
  exact (analytic_branch ((valid_iff t).mp h)).comp (f := fun t ↦ t * (1-t)) (by fun_prop)

section Projections
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {f : E → F × G} {x : E}

@[local fun_prop] private theorem analytic_fst (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y ↦ (f y).1) x :=
  ((ContinuousLinearMap.fst ℂ F G).analyticAt _).comp h

@[local fun_prop] private theorem analytic_snd (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y ↦ (f y).2) x :=
  ((ContinuousLinearMap.snd ℂ F G).analyticAt _).comp h

end Projections
attribute [local fun_prop] analytic_fst analytic_snd

namespace Surface

abbrev Ambient := ℂ × ℂ × ℂ

def X : Set Ambient := {p | p.1 ≠ 0 ∧ Valid p.2.1 ∧
  p.2.2 ^ 2 = (p.2.1 - 3) ^ 2 * (1 - 4 * p.1)}

def Y : Set (ℂ × ℂ) := {p | Valid p.1 ∧ Valid p.2}

def resolve (p : ℂ × ℂ) : Ambient := (p.1 * (1-p.1),p.2,(p.2-3)*(2*p.1-1))

theorem image_resolve : resolve '' Y = X := by
  ext ⟨s,u,z⟩
  constructor
  · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,e⟩
    rw [← e]
    exact ⟨(valid_iff t).mp ht,hv,(Branch.surfaceParam t v).1⟩
  · rintro ⟨hs,hu,hz⟩
    change z^2 = (u-3)^2 * (1-4*s) at hz
    obtain ⟨t,ht,hzt⟩ : ∃ t : ℂ, t * (1-t) = s ∧ (u-3)*(2*t-1) = z := by
      by_cases h : u = 3
      · obtain ⟨t,ht⟩ := exists_param s
        have hz₀ : z = 0 := by simpa [h] using hz
        exact ⟨t,ht,by simp [h,hz₀]⟩
      exact (Branch.surfaceInverse two_ne_zero h hz).exists
    exact ⟨(t,u),⟨(valid_iff t).mpr (ht.symm ▸ (show s ≠ 0 from hs)),hu⟩,
      Prod.ext ht (Prod.ext rfl hzt)⟩

def periodMap (p : Ambient) : Target 2 := coarse ![branchJ p.1,Branch.legendreJ p.2.1]

theorem period_resolve (p : ℂ × ℂ) :
    periodMap (resolve p) = productPeriod ![p.1,p.2] := by
  apply congrArg (coarse (n := 2))
  funext i
  fin_cases i
  · exact branchJ_param _
  · rfl

theorem continuous_period : ContinuousOn periodMap X := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply (continuous_coarse 2).continuousAt.comp (f := fun y : Ambient ↦
    ![branchJ y.1,Branch.legendreJ y.2.1])
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (analytic_branch hp.1).continuousAt.comp (f := Prod.fst) (by fun_prop)
  · exact (analytic_j hp.2.1).continuousAt.comp (f := fun y : Ambient ↦ y.2.1) (by fun_prop)

theorem finite_resolved_fibers (q : Target 2) :
    {p ∈ Y | periodMap (resolve p) = q}.Finite := by
  refine ((product_fibers q).image (fun t ↦ (t 0,t 1))).subset ?_
  rintro p ⟨hp,he⟩
  rw [period_resolve] at he
  exact ⟨![p.1,p.2],⟨by intro i; fin_cases i; exact hp.1; exact hp.2,he⟩,rfl⟩

theorem finite_fibers (q : Target 2) : {p ∈ X | periodMap p = q}.Finite := by
  refine ((finite_resolved_fibers q).image resolve).subset ?_
  rintro p ⟨hp,he⟩
  rw [← image_resolve] at hp
  obtain ⟨y,hy,rfl⟩ := hp
  exact ⟨y,⟨hy,he⟩,rfl⟩

theorem resolved_lift {p : ℂ × ℂ} (hp : p ∈ Y) :
    HorizontalLiftAt Y (periodMap ∘ resolve) p := by
  apply local_product (fun y : ℂ × ℂ ↦ ![y.1,y.2])
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro i
    fin_cases i
    · exact hp.1
    · exact hp.2
  · exact Eventually.of_forall fun y _ ↦ period_resolve y

def singular (s : ℂ) : Ambient := (s,3,0)

theorem singular_mem {s : ℂ} (hs : s ≠ 0) : singular s ∈ X := by
  norm_num [X,singular,Valid,hs]

theorem not_lift : ¬ LiftAt X periodMap (singular (1/4)) := by
  apply no_lift_along 0 singular (by unfold singular; fun_prop)
  · exact (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ))) |>.eventually_mem
      (show (1/4 : ℂ) ≠ 0 by norm_num)).mono fun _ hs ↦ singular_mem hs
  · exact Eventually.of_forall fun s ↦ ⟨![branchJ s,Branch.legendreJ 3],rfl,rfl⟩

end Surface

/-! ## The cone modulo the simultaneous sign involution -/

namespace Cone

abbrev Upstairs := (ℂ × ℂ × ℂ) × ℂ × ℂ
abbrev Ambient := (ℂ × ℂ × ℂ) × ℂ × ℂ × ℂ

def Quadrics (a b c d : ℂ) := c^2 = a^2 + b^2 ∧ d^2 = a^2 + 2*b^2

def OpenParams (t a b : ℂ) := Valid t ∧ Valid (a^2+3) ∧ Valid (b^2+4)

def cover : Set Upstairs := {p | OpenParams p.1.1 p.1.2.1 p.1.2.2 ∧
  Quadrics p.1.2.1 p.1.2.2 p.2.1 p.2.2}

def involution (p : Upstairs) : Upstairs := ((1-p.1.1,p.1.2),-p.2.1,-p.2.2)

/-- The first triple is `(s,a,b)`. The other three entries are the mixed
products of the three anti-invariant coordinates `2t-1,c,d`. Their squares
are already determined by the first triple. -/
def invariants (p : Upstairs) : Ambient :=
  ((p.1.1*(1-p.1.1),p.1.2),p.2.1*p.2.2,(2*p.1.1-1)*p.2.1,(2*p.1.1-1)*p.2.2)

def X : Set Ambient := invariants '' cover

theorem involution_spec (p : Upstairs) : involution (involution p) = p ∧
    invariants (involution p) = invariants p ∧ (involution p ∈ cover ↔ p ∈ cover) := by
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  simp [involution,invariants,cover,Quadrics,OpenParams,valid_iff,mul_comm (1-t) t]
  constructor
  · constructor <;> ring
  · tauto

private theorem simultaneous_sign {x y z u v w : ℂ}
    (hx : x^2 = u^2) (hy : y^2 = v^2) (hz : z^2 = w^2)
    (hxy : x*y = u*v) (hxz : x*z = u*w) (hyz : y*z = v*w) :
    (x = u ∧ y = v ∧ z = w) ∨ (x = -u ∧ y = -v ∧ z = -w) := by
  by_cases h : x = 0
  · subst x
    have hu : u = 0 := sq_eq_zero_iff.mp (by simpa using hx.symm)
    subst u
    by_cases k : y = 0
    · subst y
      have hv : v = 0 := sq_eq_zero_iff.mp (by simpa using hy.symm)
      subst v
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with e|e
    · exact Or.inl ⟨rfl,e,mul_left_cancel₀ k (by rw [hyz,e])⟩
    · exact Or.inr ⟨neg_zero.symm,e,mul_left_cancel₀ k (by rw [hyz,e,neg_mul_neg])⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with e|e
  · exact Or.inl ⟨e,mul_left_cancel₀ h (by rw [hxy,e]),mul_left_cancel₀ h (by rw [hxz,e])⟩
  · exact Or.inr ⟨e,mul_left_cancel₀ h (by rw [hxy,e,neg_mul_neg]),
      mul_left_cancel₀ h (by rw [hxz,e,neg_mul_neg])⟩

/-- These are actual orbit coordinates, including over the fixed point. -/
theorem invariants_eq_iff {p q : Upstairs}
    (hp : Quadrics p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (hq : Quadrics q.1.2.1 q.1.2.2 q.2.1 q.2.2) :
    invariants p = invariants q ↔ p = q ∨ p = involution q := by
  refine ⟨?_,by rintro (rfl|rfl); exact rfl; exact (involution_spec _).2.1⟩
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  rcases q with ⟨⟨v,A,B⟩,C,D⟩
  simp only [invariants,Prod.mk.injEq]
  rintro ⟨⟨ht,rfl,rfl⟩,hcd,hc,hd⟩
  have ht' : (2*t-1)^2 = (2*v-1)^2 := by linear_combination -4*ht
  rcases simultaneous_sign ht' (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) hc hd hcd with
    ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · exact Or.inl ⟨⟨by linear_combination e/2,rfl,rfl⟩,rfl,rfl⟩
  · have he : t = 1-v := by linear_combination e/2
    subst t
    exact Or.inr rfl

def periodMap (p : Ambient) : Target 3 := coarse ![branchJ p.1.1,
  Branch.legendreJ (p.1.2.1^2+3),Branch.legendreJ (p.1.2.2^2+4)]

def params (p : Upstairs) : Fin 3 → ℂ := ![p.1.1,p.1.2.1^2+3,p.1.2.2^2+4]

theorem period_invariants (p : Upstairs) : periodMap (invariants p) = productPeriod (params p) := by
  apply congrArg (coarse (n := 3))
  funext i
  fin_cases i
  · exact branchJ_param _
  · rfl
  · rfl

set_option maxHeartbeats 600000 in
theorem continuous_period : ContinuousOn periodMap X := by
  intro p hp
  have hv : p.1.1 ≠ 0 ∧ Valid (p.1.2.1^2+3) ∧ Valid (p.1.2.2^2+4) := by
    obtain ⟨y,hy,rfl⟩ := hp
    exact ⟨(valid_iff _).mp hy.1.1,hy.1.2⟩
  apply ContinuousAt.continuousWithinAt
  apply (continuous_coarse 3).continuousAt.comp (f := fun y : Ambient ↦
    ![branchJ y.1.1,Branch.legendreJ (y.1.2.1^2+3),Branch.legendreJ (y.1.2.2^2+4)])
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (analytic_branch hv.1).continuousAt.comp (f := fun y : Ambient ↦ y.1.1) (by fun_prop)
  · exact (analytic_j hv.2.1).continuousAt.comp (f := fun y : Ambient ↦ y.1.2.1^2+3) (by fun_prop)
  · exact (analytic_j hv.2.2).continuousAt.comp (f := fun y : Ambient ↦ y.1.2.2^2+4) (by fun_prop)

private theorem finite_sqrt (x : ℂ) : {z : ℂ | z^2 = x}.Finite := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  exact ((finite_singleton (-w)).insert w).subset fun _ h ↦ sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem finite_params (t : Fin 3 → ℂ) : {p ∈ cover | params p = t}.Finite := by
  let a := t 1 - 3
  let b := t 2 - 4
  refine (((finite_singleton (t 0)).prod ((finite_sqrt a).prod (finite_sqrt b))).prod
    ((finite_sqrt (a+b)).prod (finite_sqrt (a+2*b)))).subset ?_
  rintro ⟨⟨u,x,y⟩,z,w⟩ ⟨hp,he⟩
  have hx : x^2 = a := eq_sub_of_add_eq (congrFun he 1)
  have hy : y^2 = b := eq_sub_of_add_eq (congrFun he 2)
  exact ⟨⟨congrFun he 0,hx,hy⟩,hp.2.1.trans (by rw [← hx,← hy]),
    hp.2.2.trans (by rw [← hx,← hy])⟩

theorem finite_fibers (q : Target 3) : {p ∈ X | periodMap p = q}.Finite := by
  refine (((product_fibers q).biUnion fun t _ ↦ finite_params t).image invariants).subset ?_
  rintro _ ⟨⟨p,hp,rfl⟩,he⟩
  rw [period_invariants] at he
  have hv : ∀ i, Valid (params p i) := by
    intro i
    fin_cases i
    · exact hp.1.1
    · exact hp.1.2.1
    · exact hp.1.2.2
  exact ⟨p,mem_biUnion ⟨hv,he⟩ ⟨hp,rfl⟩,rfl⟩

def vertex (s : ℂ) : Ambient := ((s,0,0),0,0,0)

theorem vertex_mem {s : ℂ} (hs : s ≠ 0) : vertex s ∈ X := by
  obtain ⟨t,ht⟩ := exists_param s
  refine ⟨((t,0,0),0,0),⟨⟨(valid_iff t).mpr (by rwa [ht]),?_⟩,?_⟩,?_⟩
  · norm_num [Valid]
  · norm_num [Quadrics]
  · simp [invariants,vertex,ht]

theorem not_lift : ¬ LiftAt X periodMap (vertex (1/4)) := by
  apply no_lift_along 0 vertex (by unfold vertex; fun_prop)
  · exact (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ))) |>.eventually_mem
      (show (1/4 : ℂ) ≠ 0 by norm_num)).mono fun _ hs ↦ vertex_mem hs
  · exact Eventually.of_forall fun s ↦ ⟨_,rfl,rfl⟩

/-! ## Both affine charts of the resolved quotient

Use coordinates `(r, (t,a,b), c,d)` on the double cover with `a=1` or `b=1`.
The actual cone point is `(t,ra,rb,rc,rd)`. The direction is still recorded
when `r=0`. The invariant coordinates are the same as before for the direction.
-/

def normalized (i : Bool) (p : Upstairs) := (if i then p.1.2.1 else p.1.2.2) = 1

def scale (r : ℂ) (p : Upstairs) : Upstairs :=
  ((p.1.1,r*p.1.2.1,r*p.1.2.2),r*p.2.1,r*p.2.2)

def chartCover (i : Bool) : Set (ℂ × Upstairs) := {x | normalized i x.2 ∧
  Quadrics x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2 ∧ scale x.1 x.2 ∈ cover}

def chartProjection (x : ℂ × Upstairs) : ℂ × Ambient := (x.1,invariants x.2)

def Y (i : Bool) := chartProjection '' chartCover i

def resolve (x : ℂ × Ambient) : Ambient :=
  ((x.2.1.1,x.1*x.2.1.2.1,x.1*x.2.1.2.2),x.1^2*x.2.2.1,x.1*x.2.2.2.1,x.1*x.2.2.2.2)

theorem resolve_projection (x : ℂ × Upstairs) :
    resolve (chartProjection x) = invariants (scale x.1 x.2) := by
  simp only [resolve,chartProjection,invariants,scale,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_⟩ <;> ring

private theorem quadrics_zero {c d : ℂ} (hq : Quadrics 0 0 c d) : c = 0 ∧ d = 0 := by
  simpa [Quadrics] using hq

private theorem chart_over {p : Upstairs} (hp : p ∈ cover) :
    ∃ (i : Bool) (x : ℂ × Upstairs), x ∈ chartCover i ∧ scale x.1 x.2 = p := by
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  have hq : Quadrics a b c d := hp.2
  have h (i : Bool) (r : ℂ) (hr : r ≠ 0) (he : (if i then a else b) = r) :
      ∃ x : ℂ × Upstairs, x ∈ chartCover i ∧ scale x.1 x.2 = ((t,a,b),c,d) := by
    let y : Upstairs := ((t,a/r,b/r),c/r,d/r)
    have hy : scale r y = ((t,a,b),c,d) := by simp [scale,y,mul_div_cancel₀ _ hr]
    refine ⟨(r,y),⟨?_,?_,hy.symm ▸ hp⟩,hy⟩
    · change (if i then a/r else b/r) = 1
      rw [← ite_div,he,div_self hr]
    · change Quadrics (a/r) (b/r) (c/r) (d/r)
      simp only [Quadrics,div_pow,hq.1,hq.2]
      constructor <;> ring
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a b
      obtain ⟨rfl,rfl⟩ := quadrics_zero hq
      exact ⟨true,(0,((t,1,0),1,1)),⟨rfl,by norm_num [Quadrics],
        by simpa [scale] using hp⟩,by simp [scale]⟩
    exact ⟨false,h false b hb rfl⟩
  exact ⟨true,h true a ha rfl⟩

theorem image_resolve : (⋃ i, resolve '' Y i) = X := by
  ext p
  constructor
  · intro h
    obtain ⟨i,_,⟨x,hx,rfl⟩,rfl⟩ := mem_iUnion.mp h
    exact ⟨_,hx.2.2,(resolve_projection x).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,x,hx,rfl⟩ := chart_over hy
    exact mem_iUnion.mpr ⟨i,_,mem_image_of_mem _ hx,resolve_projection x⟩

/-- An analytic square root through a specified nonzero root, by the inverse
function theorem. No global choice of a slit plane is needed. -/
private theorem analytic_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ} (hf : AnalyticAt ℂ f x) {v : ℂ} (hv : v ≠ 0) (he : f x = v^2) :
    ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ r x = v ∧ ∀ᶠ y in 𝓝 x, r y ≠ 0 ∧ r y ^ 2 = f y := by
  have hp : AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) v := analyticAt_id.fun_pow 2
  have hd : deriv (fun t : ℂ ↦ t ^ 2) v ≠ 0 := by rw [deriv_pow_field]; norm_num [hv]
  obtain ⟨r,hr,hrv,hrf⟩ : ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ r x = v ∧
      ∀ᶠ y in 𝓝 x, r y ^ 2 = f y := by
    refine ⟨_,(hp.analyticAt_localInverse hd).comp_of_eq hf he,?_,?_⟩
    · rw [Function.comp_apply,he]
      exact (hp.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
    · have ht : Tendsto f (𝓝 x) (𝓝 (v^2)) := he ▸ hf.continuousAt
      exact ht.eventually (hp.hasStrictDerivAt.eventually_right_inverse hd)
  exact ⟨r,hr,hrv,(hr.continuousAt.eventually_ne (hrv ▸ hv)).and hrf⟩

private def anti (k : Bool) (p : Upstairs) := if k then p.2.1 else p.2.2

private def square (k : Bool) (z : Ambient) :=
  if k then z.1.2.1^2 + z.1.2.2^2 else z.1.2.1^2 + 2*z.1.2.2^2

private theorem square_eq (k : Bool) {p : Upstairs}
    (hp : Quadrics p.1.2.1 p.1.2.2 p.2.1 p.2.2) :
    square k (invariants p) = anti k p ^ 2 := by
  cases k
  · exact hp.2.symm
  · exact hp.1.symm

private theorem anti_ne {i : Bool} {p : Upstairs} (h : normalized i p)
    (hq : Quadrics p.1.2.1 p.1.2.2 p.2.1 p.2.2) : ∃ k, anti k p ≠ 0 := by
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  by_contra! he
  have hc : c = 0 := he true
  have hd : d = 0 := he false
  subst c d
  change Quadrics a b 0 0 at hq
  have ha : a = 0 := sq_eq_zero_iff.mp (by linear_combination hq.2 - 2*hq.1)
  have hb : b = 0 := sq_eq_zero_iff.mp (by linear_combination hq.1 - hq.2)
  simp [normalized,ha,hb] at h

private def reconstruct (k : Bool) (z : Ambient) (w : ℂ) : Upstairs :=
  let m := if k then z.2.2.1 else z.2.2.2
  (((1 + m/w)/2,z.1.2),if k then (w,z.2.1/w) else (z.2.1/w,w))

private theorem reconstruct_self (k : Bool) (p : Upstairs) (h : anti k p ≠ 0) :
    reconstruct k (invariants p) (anti k p) = p := by
  rcases p with ⟨⟨t,a,b⟩,c,d⟩
  cases k <;> simp [anti] at h <;>
    simp [reconstruct,invariants,anti,mul_div_cancel_right₀ _ h,mul_div_cancel_left₀ _ h]

private theorem reconstruct_choice {k : Bool} {p : Upstairs} {w : ℂ} (hw : w ≠ 0)
    (he : w ^ 2 = anti k p ^ 2) :
    reconstruct k (invariants p) w = p ∨ reconstruct k (invariants p) w = involution p := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · subst w
    exact Or.inl (reconstruct_self k p hw)
  · have hi : w = anti k (involution p) := by cases k <;> exact e
    exact Or.inr (by rw [← (involution_spec p).2.1,hi]; exact reconstruct_self k _ (hi ▸ hw))

private theorem chart_involution {i : Bool} {x : ℂ × Upstairs} (hx : x ∈ chartCover i) :
    (x.1,involution x.2) ∈ chartCover i := by
  refine ⟨hx.1,?_,?_⟩
  · simpa only [Quadrics,involution,neg_sq] using hx.2.1
  · have hs : scale x.1 (involution x.2) = involution (scale x.1 x.2) := by
      simp [involution,scale]
    exact hs.symm ▸ ((involution_spec _).2.2.mpr hx.2.2)

set_option maxHeartbeats 1000000 in
/-- The double cover has a local analytic section through *each* marking,
including every point over the vertex. -/
theorem local_section_through {i : Bool} {p : ℂ × Upstairs} (hp : p ∈ chartCover i) :
    ∃ l : ℂ × Ambient → ℂ × Upstairs, AnalyticAt ℂ l (chartProjection p) ∧
      l (chartProjection p) = p ∧ ∀ᶠ y in 𝓝 (chartProjection p),
        y ∈ Y i → l y ∈ chartCover i ∧ chartProjection (l y) = y := by
  obtain ⟨k,hk⟩ := anti_ne hp.1 hp.2.1
  have ha : AnalyticAt ℂ (fun x : ℂ × Ambient ↦ square k x.2) (chartProjection p) := by
    cases k <;> simp only [square,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  obtain ⟨r,hr,hrp,hrf⟩ := analytic_root ha hk (square_eq k hp.2.1)
  let l (x : ℂ × Ambient) := (x.1,reconstruct k x.2 (r x))
  have hn : r (chartProjection p) ≠ 0 := hrp ▸ hk
  refine ⟨l,?_,?_,?_⟩
  · cases k <;> simp only [l,reconstruct,Bool.false_eq_true,ite_false,ite_true] <;>
      fun_prop (disch := exact hn)
  · refine Prod.ext rfl ?_
    change reconstruct k (invariants p.2) (r (chartProjection p)) = p.2
    rw [hrp,reconstruct_self k p.2 hk]
  · filter_upwards [hrf] with y hy hY
    obtain ⟨x,hx,rfl⟩ := hY
    have he := reconstruct_choice hy.1 (hy.2.trans (square_eq k hx.2.1))
    rcases he with e|e
    · have hl : l (chartProjection x) = x := Prod.ext rfl e
      rw [hl]
      exact ⟨hx,rfl⟩
    · have hl : l (chartProjection x) = (x.1,involution x.2) := Prod.ext rfl e
      rw [hl]
      exact ⟨chart_involution hx,Prod.ext rfl (involution_spec x.2).2.1⟩

set_option maxHeartbeats 1000000 in
/-- The map on both charts of the resolved quotient admits horizontal lifts. -/
theorem resolved_lift {i : Bool} {x : ℂ × Ambient} (hx : x ∈ Y i) :
    HorizontalLiftAt (Y i) (periodMap ∘ resolve) x := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨l,hl,hlp,he⟩ := local_section_through hp
  let t (y : ℂ × Ambient) := params (scale (l y).1 (l y).2)
  apply local_product t
  · intro j
    fin_cases j <;> simp [t,params,scale] <;> fun_prop
  · intro j
    unfold t
    rw [hlp]
    fin_cases j
    · exact hp.2.2.1.1
    · exact hp.2.2.1.2.1
    · exact hp.2.2.1.2.2
  · filter_upwards [he] with y hy hY
    have h := (hy hY).2
    exact (congrArg (periodMap ∘ resolve) h.symm).trans
      ((congrArg periodMap (resolve_projection (l y))).trans (period_invariants _))

/-- On the exceptional divisor the second and third parameters are 3 and 4.
Already in the `a = 1` chart, the `b` coordinate runs over the whole line. -/
theorem infinite_resolved_fiber {s : ℂ} (hs : s ≠ 0) :
    {x ∈ Y true | periodMap (resolve x) = periodMap (vertex s)}.Infinite := by
  obtain ⟨t,ht⟩ := exists_param s
  intro h
  apply Set.infinite_univ (α := ℂ)
  refine (h.image (fun x ↦ x.2.1.2.2)).subset ?_
  intro b _
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1^2 + b^2) (by decide : 0 < 2)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (1^2 + 2*b^2) (by decide : 0 < 2)
  let p : ℂ × Upstairs := (0,((t,1,b),c,d))
  have hv : Valid t := (valid_iff t).mpr (by rwa [ht])
  have hp : p ∈ chartCover true := by
    refine ⟨rfl,⟨hc,hd⟩,?_⟩
    norm_num [p,scale,cover,Quadrics,OpenParams,hv,Valid,hv.1,hv.2]
  have he : resolve (chartProjection p) = vertex s := by
    rw [resolve_projection]
    simp [p,scale,invariants,vertex,ht]
  exact ⟨chartProjection p,⟨mem_image_of_mem _ hp,congrArg periodMap he⟩,rfl⟩

end Cone

/-! ## The polarization on the direct sum -/

abbrev Space (n : ℕ) := Fin n → V

def sumForm (v w : Space n) := ∑ i, form (v i) (w i)

def realStructure (v : Space n) : Space n := fun i ↦ bar (v i)

def change (γ : Γ n) : Space n →ₗ[ℂ] Space n where
  toFun v i := act (γ.left i) (v (γ.right.symm i))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c v := funext fun i ↦ map_smul (act (γ.left i)) c (v (γ.right.symm i))

theorem change_mul (γ δ : Γ n) (v : Space n) : change (γ * δ) v = change γ (change δ v) :=
  funext fun i ↦ act_mul (γ.left i) (δ.left (γ.right.symm i)) _

theorem change_one (v : Space n) : change 1 v = v := funext fun i ↦ act_one (v i)

set_option maxHeartbeats 2200000 in
def sumRepresentation (n : ℕ) : Γ n →* (Space n ≃ₗ[ℂ] Space n) where
  toFun γ := LinearEquiv.ofLinearMap (change γ) (change γ⁻¹)
    (by apply LinearMap.ext; intro v; simp [← change_mul,change_one])
    (by apply LinearMap.ext; intro v; simp [← change_mul,change_one])
  map_one' := LinearEquiv.ext change_one
  map_mul' γ δ := LinearEquiv.ext (change_mul γ δ)

theorem change_real (γ : Γ n) (v : Space n) :
    change γ (realStructure v) = realStructure (change γ v) :=
  funext fun i ↦ act_bar (γ.left i) (v (γ.right.symm i))

theorem change_isometry (γ : Γ n) (v w : Space n) :
    sumForm (change γ v) (change γ w) = sumForm v w := by
  simp only [sumForm,change,LinearMap.coe_mk,AddHom.coe_mk,isometry]
  exact Equiv.sum_comp γ.right.symm (fun i ↦ form (v i) (w i))

def hodge (z : Domain n) : Submodule ℂ (Space n) := Submodule.pi univ (fun i ↦ line (z i))

theorem flag_one {E : Type} (l : E → Domain n) (x : E) : flags l x 1 = hodge (l x) := by
  simp [flags,hodge]

private theorem change_mem (γ : Γ n) {z : Domain n} {v : Space n} (hv : v ∈ hodge z) :
    change γ v ∈ hodge (γ • z) := by
  intro i _
  have h : act (γ.left i) (v (γ.right.symm i)) ∈
      (line (z (γ.right.symm i))).map (act (γ.left i)) :=
    ⟨_,hv (γ.right.symm i) (mem_univ _),rfl⟩
  rw [act_line] at h
  exact h

theorem change_hodge (γ : Γ n) (z : Domain n) :
    (hodge z).map (change γ) = hodge (γ • z) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact change_mem γ hv
  · intro v hv
    refine ⟨change γ⁻¹ v,?_,by rw [← change_mul,mul_inv_cancel,change_one]⟩
    change change γ⁻¹ v ∈ hodge z
    simpa only [inv_smul_smul] using change_mem γ⁻¹ hv

theorem sum_isotropic {z : Domain n} {v w : Space n} (hv : v ∈ hodge z) (hw : w ∈ hodge z) :
    sumForm v w = 0 :=
  Finset.sum_eq_zero fun i _ ↦ isotropic (hv i (mem_univ _)) (hw i (mem_univ _))

theorem sum_positive {z : Domain n} {v : Space n} (hv : v ∈ hodge z) (hne : v ≠ 0) :
    0 < (Complex.I * sumForm v (realStructure v)).re := by
  rw [sumForm,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_pos'
  · intro i _
    by_cases h : v i = 0
    · simp [realStructure,h,form]
    exact (positive (hv i (mem_univ _)) h).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_univ _,positive (hv i (mem_univ _)) hi⟩

/-- The fixed Hodge number is the number of elliptic factors. -/
theorem hodge_rank (z : Domain n) : Module.finrank ℂ (hodge z) = n := by
  let e : hodge z ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i ↦ (v.val i).2
      invFun := fun a ↦ ⟨fun i ↦ a i • vector (z i),fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        apply Prod.ext
        · exact (mem_line.mp (v.property i (mem_univ _))).symm
        · simp [vector]
      right_inv := by intro a; funext i; simp [vector]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem hodge_injective : Function.Injective (hodge (n := n)) := by
  intro z w h
  have hv : (fun i ↦ vector (z i)) ∈ hodge w := by
    rw [← h]
    exact fun _ _ ↦ Submodule.mem_span_singleton_self _
  funext i
  exact UpperHalfPlane.ext (by simpa [vector] using mem_line.mp (hv i (mem_univ _)))

theorem project_eq_iff_hodge {z w : Domain n} : project z = project w ↔
    ∃ γ : Γ n, (hodge w).map (change γ) = hodge z := by
  simp only [project,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,
    change_hodge,hodge_injective.eq_iff]

def conjugate (z : Domain n) : Submodule ℂ (Space n) :=
  Submodule.pi univ (fun i ↦ conjugateLine (z i))

theorem conjugate_iff_mem (z : Domain n) (v : Space n) :
    realStructure v ∈ conjugate z ↔ v ∈ hodge z := by
  simp [realStructure,conjugate,hodge,Submodule.mem_pi,conjugate_iff]

theorem hodge_split (z : Domain n) : IsCompl (hodge z) (conjugate z) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hw
    funext i
    exact Submodule.disjoint_def.mp (WeightOne.split (z i)).disjoint (v i)
      (hv i (mem_univ _)) (hw i (mem_univ _))
  · rw [codisjoint_iff,eq_top_iff]
    intro v _
    have h (i : Fin n) : v i ∈ line (z i) ⊔ conjugateLine (z i) := by
      rw [codisjoint_iff.mp (WeightOne.split (z i)).codisjoint]
      exact Submodule.mem_top
    choose a ha b hb he using fun i ↦ Submodule.mem_sup.mp (h i)
    exact Submodule.mem_sup.mpr ⟨a,fun i _ ↦ ha i,b,fun i _ ↦ hb i,funext he⟩

/-! ## Interfaces for the analytic assertions of Theorem 7.1 -/

/-- The surface map has finite fibres even after normalization. -/
theorem surface_period :
    Countable (Γ 2) ∧ ContinuousOn Surface.periodMap Surface.X ∧
    Surface.resolve '' Surface.Y = Surface.X ∧
    (∀ q, {p ∈ Surface.X | Surface.periodMap p = q}.Finite ∧
      {p ∈ Surface.Y | Surface.periodMap (Surface.resolve p) = q}.Finite) ∧
    (∀ p ∈ Surface.Y, HorizontalLiftAt Surface.Y (Surface.periodMap ∘ Surface.resolve) p) ∧
    Surface.singular (1/4) ∈ Surface.X ∧
    ¬ LiftAt Surface.X Surface.periodMap (Surface.singular (1/4)) :=
  ⟨countable_Γ _,Surface.continuous_period,Surface.image_resolve,
    fun q ↦ ⟨Surface.finite_fibers q,Surface.finite_resolved_fibers q⟩,
    fun _ h ↦ Surface.resolved_lift h,Surface.singular_mem (by norm_num),Surface.not_lift⟩

/-- The threefold map has finite fibres downstairs. Both resolved charts have
horizontal lifts, and the exceptional fibre over the branch point is infinite. -/
theorem cone_period :
    Countable (Γ 3) ∧ ContinuousOn Cone.periodMap Cone.X ∧
    (⋃ i, Cone.resolve '' Cone.Y i) = Cone.X ∧
    (∀ q, {p ∈ Cone.X | Cone.periodMap p = q}.Finite) ∧
    (∀ i, ∀ p ∈ Cone.Y i, HorizontalLiftAt (Cone.Y i) (Cone.periodMap ∘ Cone.resolve) p) ∧
    {p ∈ Cone.Y true | Cone.periodMap (Cone.resolve p) = Cone.periodMap (Cone.vertex (1/4))}.Infinite ∧
    Cone.vertex (1/4) ∈ Cone.X ∧ ¬ LiftAt Cone.X Cone.periodMap (Cone.vertex (1/4)) :=
  ⟨countable_Γ _,Cone.continuous_period,Cone.image_resolve,Cone.finite_fibers,
    fun _ _ h ↦ Cone.resolved_lift h,Cone.infinite_resolved_fiber (by norm_num),
    Cone.vertex_mem (by norm_num),Cone.not_lift⟩

end Q478.Twelve.LegendreProduct
end
