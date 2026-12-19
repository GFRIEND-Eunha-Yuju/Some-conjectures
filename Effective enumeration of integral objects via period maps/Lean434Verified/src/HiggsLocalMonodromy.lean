import HiggsBoundaryChoice
import DeepRegularCover
import ArcExtension

/-! # §4.3. Actual local monodromy on the chosen window

Use the representation into the group of all chart and arrow transports.
An infinite-order test on positive words selects the disc-test boundary.
One ramification index kills every finite-order coordinate meridian.
Partial filling is factorisation of the representation through the induced
map on fundamental groups. For full filling we also give an isomorphism
of the actual pullback covering with the product with its base fibre.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection Resolved
open LogPullback Q478.Twelve.PeriodFrames Q478.Hodge
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] discreteGL discreteGL_spec FinitePatch.irr FinitePatch.sm
  SelectedFrame.Restriction.top

namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {n : ℕ}

def route (y : P.O.ratPt) : Path r.o y := by
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  exact PathConnectedSpace.somePath _ _

def localTuple (t : C(Fin n → Circle,P.O.ratPt)) (p : Path r.o (t 1))
    (i : Fin n) : F.C.loopGroup r.b := r.monodromy (basedAxes t p i)

theorem tuple_commute (t : C(Fin n → Circle,P.O.ratPt)) (p : Path r.o (t 1)) (i k : Fin n) :
    Commute (r.localTuple t p i) (r.localTuple t p k) :=
  (basedAxes_commute t p i k).map r.monodromy

theorem tuple_word_iff (t : C(Fin n → Circle,P.O.ratPt)) (p : Path r.o (t 1)) (a : Fin n → ℕ) :
    word (r.localTuple t p) a = 1 ↔
      F.B.FixedLoop F.C.covering F.C.laws (word (axis t) a).toPath := by
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom
  have eq : r.monodromy (e (word (axis t) a)) = word (r.localTuple t p) a := by
    rw [map_word,map_word]
    rfl
  rw [← eq]
  exact (r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains r.x _).trans ((Window.monodromy_change r.hv p _).trans
      (F.B.fixedLoop_iff F.C.covering F.C.laws r.hv r.comparison _).symm)

variable (A : BoundaryTori j)

/-- A single arbitrary access path for each representative suffices. The exponents
are strictly positive on the whole stratum, including the crossing branches. -/
theorem retained_iff_infinite (i : Fin A.n)
    (p : ∀ c, Path r.o ((A.tori i).torus c 1)) :
    i ∈ F.retained A ↔ ∀ c (a : Fin ((A.tori i).k c) → ℕ), (∀ k, 0 < a k) →
      ¬ IsOfFinOrder (word (r.localTuple ((A.tori i).torus c) (p c)) a) := by
  rw [F.mem_retained_iff, discTest_iff_torus_words r.hv r.comparison A.hs A.support (A.tori i)]
  constructor
  · intro h c a ha fin
    let g := r.localTuple ((A.tori i).torus c) (p c)
    let m := orderOf (word g a)
    have hm : 0 < m := fin.orderOf_pos
    have he : word g a ^ m = 1 := pow_orderOf_eq_one _
    rw [word_pow g a m (r.tuple_commute _ _)] at he
    exact h c _ (fun k => Nat.mul_pos (ha k) hm) ((r.tuple_word_iff _ (p c) _).mp he)
  · intro h c a ha fix
    apply h c a ha
    rw [(r.tuple_word_iff _ (p c) a).mpr fix]
    exact IsOfFinOrder.one

/-- Test in the same group in which the finite quotient will be taken. -/
def selected : Set (Fin A.n) := {i | ∀ c,
  let t := (A.tori i).torus c
  let g := r.localTuple t (r.route (t 1))
  (word g (fun _ => 1))⁻¹ ∉ Submonoid.closure (Set.range g)}

theorem selected_eq_retained : r.selected A = F.retained A := by
  ext i
  rw [F.mem_retained_iff, discTest_iff_torus_words r.hv r.comparison A.hs A.support (A.tori i)]
  constructor
  · intro h c a ha fix
    exact h c ((positive_relation_iff _ (r.tuple_commute _ _)).mp
      ⟨a,ha,(r.tuple_word_iff _ _ a).mpr fix⟩)
  · intro h c
    dsimp only
    intro rel
    obtain ⟨a,ha,eq⟩ := (positive_relation_iff _ (r.tuple_commute _ _)).mpr rel
    exact h c a ha ((r.tuple_word_iff _ _ a).mp eq)

theorem selected_divisor : A.divisor (r.selected A) = F.maxBoundary A := by
  rw [r.selected_eq_retained]; rfl

/-- One index kills precisely the torsion elements in the whole transport group.
In particular it is independent of the SNC model, path, chart and stratum. -/
theorem uniform_index : ∃ m : ℕ, 0 < m ∧ ∀ g : F.C.loopGroup r.b, IsOfFinOrder g ↔ g ^ m = 1 := by
  let Γ := F.C.loopGroup r.b
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr r.fg
  obtain ⟨q,_,free⟩ := torsionFree_refinement ((complexMatrix _).comp Γ.subtype)
    ((complexMatrix_injective _).comp Subtype.coe_injective) (ofHom (1 : Γ →* Unit))
  refine ⟨Nat.card q.carrier, Nat.card_pos, fun g => ⟨fun h => ?_, fun e => ?_⟩⟩
  · apply free _ _ h.pow
    rw [map_pow, pow_card_eq_one']
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.card_pos,e⟩

end SelectedFrame.Restriction

namespace LocalFrames
variable {X V B : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace B]
    {v : V → X} {b : B}

/-- The product isomorphism fixes the labels in the actual fibre at `b`. -/
def ConstantOver (v : V → X) (d : C(B,X)) (b : B) : Prop :=
  ∃ Φ : (B × (v ⁻¹' {d b})) ≃ₜ {p : B × V // v p.2 = d p.1},
    (∀ z u, (Φ (z,u)).val.1 = z) ∧ ∀ u, (Φ (b,u)).val.2 = u.val

/-- Descended frame coverings need not be supplied with a global deck action.
Simultaneous lifts from all frames give a product, also for an empty fibre. -/
theorem constant_iff_lifts [PathConnectedSpace B] (hv : IsCoveringMap v) (d : C(B,X)) :
    ConstantOver v d b ↔ ∀ u : v ⁻¹' {d b}, ∃ L : C(B,V), L b = u.val ∧ ∀ z, v (L z) = d z := by
  let P := {p : B × V // v p.2 = d p.1}
  constructor
  · rintro ⟨Φ,base,hzero⟩ u
    exact ⟨⟨fun z => (Φ (z,u)).val.2,continuous_subtype_val.snd.comp
      (Φ.continuous.comp (continuous_id.prodMk continuous_const))⟩,hzero u,
      fun z => (Φ (z,u)).property.trans (congrArg d (base z u))⟩
  intro h
  choose L hb hl using h
  let eval (z : B) : (v ⁻¹' {d b}) → (v ⁻¹' {d z}) := fun u => ⟨L u z,hl u z⟩
  have bij (z : B) : Function.Bijective (eval z) := by
    let p := PathConnectedSpace.somePath b z
    have eq : hv.monodromy (.mk (p.map d.continuous)) = eval z := by
      funext u
      let q := (p.map (L u).continuous).cast (hb u).symm rfl
      apply hv.monodromy_eq_of_map_eq (.mk q)
      exact congrArg Path.Homotopic.Quotient.mk (show q.map hv.continuous =
        (p.map d.continuous).cast u.property (hl u z) from Path.ext (funext fun t => hl u (p t)))
    rw [← eq]
    exact hv.monodromy_bijective _
  let label (p : P) := (Equiv.ofBijective _ (bij p.val.1)).symm ⟨p.val.2,p.property⟩
  have hlabel (p : P) : L (label p) p.val.1 = p.val.2 :=
    congrArg Subtype.val ((Equiv.ofBijective _ (bij p.val.1)).apply_symm_apply ⟨p.val.2,p.property⟩)
  have hcont : Continuous label := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨U,hU,hp,inj⟩ := hv.isLocalHomeomorph.isLocallyInjective p.val.2
    have h₁ : Continuous (fun q : P => L (label p) q.val.1) :=
      (L _).continuous.comp continuous_subtype_val.fst
    have h₂ : Continuous (fun q : P => q.val.2) := continuous_subtype_val.snd
    apply (continuousAt_const (y := label p)).congr_of_eventuallyEq
    have hp₁ : L (label p) p.val.1 ∈ U := by rw [hlabel]; exact hp
    filter_upwards [h₁.continuousAt (x := p) (hU.mem_nhds hp₁),
      h₂.continuousAt (x := p) (hU.mem_nhds hp)] with q hq hq'
    apply (bij q.val.1).injective
    exact Subtype.ext ((hlabel q).trans (inj hq hq' ((hl _ _).trans q.property.symm)).symm)
  let Φ : B × (v ⁻¹' {d b}) → P := fun p => ⟨(p.1,L p.2 p.1),hl _ _⟩
  have left : Function.LeftInverse (fun p : P => (p.val.1,label p)) Φ := by
    rintro ⟨z,u⟩
    exact Prod.ext rfl ((bij z).injective (Subtype.ext (hlabel (Φ (z,u)))))
  have right : Function.RightInverse (fun p : P => (p.val.1,label p)) Φ :=
    fun p => Subtype.ext (Prod.ext rfl (hlabel p))
  have := (hv (d b)).discreteTopology_fiber
  have cont : Continuous Φ := continuous_prod_of_discrete_right.mpr fun u =>
    (continuous_id.prodMk (L u).continuous).subtype_mk _
  exact ⟨⟨⟨Φ,_,left,right⟩,cont,continuous_subtype_val.fst.prodMk hcont⟩,fun _ _ => rfl,hb⟩

end LocalFrames

namespace PolyDisc
variable {X : Type} [TopologicalSpace X] {n m : ℕ} {ρ s : ℝ}
    {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n ρ))
    (hρ : 0 < ρ) (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1)

/-- Simultaneous ramification of the normal coordinates on a unit polydisc. -/
def kummer (hc : ContinuousOn χ (domain n ρ)) (hρ : 0 < ρ) (hm : 0 < m) :
    C((Fin n → punctured 1), X) where
  toFun z := χ (0,fun i => (ρ : ℂ) * (z i).val ^ m)
  continuous_toFun := by
    apply hc.comp_continuous (f := fun z : Fin n → punctured 1 =>
      (0,fun i => (ρ : ℂ) * (z i).val ^ m)) (by fun_prop)
    intro z
    refine ⟨by simpa using hρ,fun i => ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
      (pow_ne_zero _ (z i).property.1),?_⟩⟩
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ (pow_lt_one₀ (norm_nonneg _) (z i).property.2 hm.ne')

theorem centre_mem (n : ℕ) (hρ : 0 < ρ) (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1) :
    ((0,fun _ => (ρ : ℂ) * (s : ℂ) ^ m) : ℂ × (Fin n → ℂ)) ∈ domain n ρ := by
  refine ⟨by simpa using hρ,fun i => ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne')
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')),?_⟩⟩
  rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hs,abs_of_pos hρ]
  exact mul_lt_of_lt_one_right hρ (pow_lt_one₀ hs.le hs1 hm.ne')

theorem kummer_base : kummer hc hρ hm (base n hs hs1) =
    normalTorus hc (centre_mem n hρ hm hs hs1) 1 := by
  simp [kummer,base,Disc.point,normalTorus,torus]

/-- Compute the induced map on the actual fundamental groups, with the
basepoint equality explicit. Pointwise multiplication of circle loops gives
powers in the fundamental group of the torus. -/
theorem kummer_axis (i : Fin n) :
    FundamentalGroup.mapOfEq (kummer hc hρ hm) (kummer_base hc hρ hm hs hs1)
      (axisClass hs hs1 i) = LocalSystem.axis (normalTorus hc (centre_mem n hρ hm hs hs1)) i ^ m := by
  let t := normalTorus hc (centre_mem n hρ hm hs hs1)
  let d := kummer hc hρ hm
  let e : d (base n hs hs1) = t 1 := kummer_base hc hρ hm hs hs1
  change FundamentalGroup.mapOfEq d e (axisClass hs hs1 i) =
    (FundamentalGroup.map t 1 (loopClass _ (axisLoop turn i))) ^ m
  rw [← map_pow,← map_pow]
  have path_eq : ((axis hs hs1 i).map d.continuous).cast e.symm e.symm =
      (loopPath ((axisLoop turn i) ^ m)).map t.continuous := by
    apply Path.ext
    funext u
    apply congrArg χ
    refine Prod.ext rfl (funext fun k => ?_)
    change (ρ : ℂ) * (((if k = i then Disc.generator hs hs1 else
      Path.refl (Disc.point hs hs1)) u).val ^ m) =
        ((ρ : ℂ) * (s : ℂ) ^ m) * ((↑(((axisLoop turn i) ^ m).val u k)) : ℂ)
    rw [Subgroup.coe_pow,ContinuousMap.pow_apply,Pi.pow_apply]
    change _ = _ * (↑((if k = i then turn u else (1 : Circle)) ^ m) : ℂ)
    by_cases h : k = i
    · simp only [ite_eq_left h]
      change (ρ : ℂ) * ((s : ℂ) * (turn u : ℂ)) ^ m = _
      simp [mul_pow,mul_assoc]
    · simp only [ite_eq_right h,one_pow,Circle.coe_one,mul_one]
      rfl
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk path_eq

end PolyDisc

open LocalFrames
namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {n : ℕ}

/-- A product of the descended covering is equivalent to triviality in the
actual transport group, with any path from the fixed frame base. -/
theorem constant_iff_rep {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] (d : C(B,P.O.ratPt)) {b : B} {x : P.O.ratPt}
    (e : d b = x) (p : Path r.o x) :
    ConstantOver r.v d b ↔
      (r.monodromy.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom).comp
        (FundamentalGroup.mapOfEq d e) = 1 := by
  subst x
  rw [constant_iff_lifts r.hv]
  have iffγ (γ : FundamentalGroup B b) :
      r.monodromy ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.mapOfEq d rfl γ)) = 1 ↔
        ∀ z, r.hv.monodromy (FundamentalGroup.map d b γ).toPath z = z := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact (r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
      r.hv r.chains r.x _).trans (Window.monodromy_change r.hv p (FundamentalGroup.map d b γ))
  constructor
  · intro h
    exact MonoidHom.ext fun γ => (iffγ γ).mpr fun z =>
      (fixed_iff_based_lift r.hv d z).mpr (h z) γ
  · intro h z
    exact (fixed_iff_based_lift r.hv d z).mp fun γ => (iffγ γ).mp (DFunLike.congr_fun h γ) z

variable {ρ s : ℝ} {m : ℕ} {χ : ℂ × (Fin n → ℂ) → P.O.ratPt}
    (hc : ContinuousOn χ (domain n ρ)) (hρ : 0 < ρ) (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1)

/-- Under any homotopy of the torus, all powers on all axes are compared
by the same conjugation, even for unrelated access paths. -/
theorem tuple_pow_change {t t' : C(Fin n → Circle,P.O.ratPt)} (h : t.Homotopic t')
    (p : Path r.o (t 1)) (p' : Path r.o (t' 1)) (i : Fin n) (m : ℕ) :
    r.localTuple t p i ^ m = 1 ↔ r.localTuple t' p' i ^ m = 1 := by
  obtain ⟨a,ha⟩ := basedAxes_homotopic h p p'
  have he : SemiconjBy (r.monodromy a) (r.localTuple t p i) (r.localTuple t' p' i) := by
    simpa only [localTuple,SemiconjBy,map_mul] using congrArg r.monodromy (ha i)
  have eq := he.pow_right m
  unfold SemiconjBy at eq
  constructor
  · intro e
    rw [e,mul_one] at eq
    exact mul_right_cancel (eq.symm.trans (one_mul _).symm)
  · intro e
    rw [e,one_mul] at eq
    exact mul_left_cancel (eq.trans (mul_one _).symm)

/-- Exact test for the simultaneous power substitution on a whole normal
polydisc. The testing torus can have different radii and tangential parameter. -/
theorem kummer_constant_iff {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n ρ)
    (p : Path r.o (normalTorus hc hv 1)) :
    ConstantOver r.v (PolyDisc.kummer hc hρ hm) (PolyDisc.base n hs hs1) ↔
      ∀ i, r.localTuple (normalTorus hc hv) p i ^ m = 1 := by
  have := Disc.pathConnected (show (0 : ℝ) < 1 from zero_lt_one)
  have := Disc.locallyPathConnected 1
  let w := PolyDisc.centre_mem n hρ hm hs hs1
  let t := normalTorus hc w
  let p' := r.route (t 1)
  rw [r.constant_iff_rep _ (PolyDisc.kummer_base hc hρ hm hs hs1) p',
    PolyDisc.eq_one_iff_axes hs hs1]
  refine forall_congr' fun i => ?_
  simp only [MonoidHom.comp_apply, PolyDisc.kummer_axis, map_pow]
  exact r.tuple_pow_change (normalTorus_homotopic hc w hv) p' p i m

/-- The quantifier on the exponent is outside *all* charts and completions.
No local finiteness, unipotence or independence hypothesis is made. -/
theorem uniform_kummer : ∃ m : ℕ, ∃ hm : 0 < m, ∀ {n : ℕ} {ρ s : ℝ}
    {χ : ℂ × (Fin n → ℂ) → P.O.ratPt} (hc : ContinuousOn χ (domain n ρ))
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) {v : ℂ × (Fin n → ℂ)}
    (hv : v ∈ domain n ρ) (p : Path r.o (normalTorus hc hv 1)),
    ConstantOver r.v (PolyDisc.kummer hc hρ hm) (PolyDisc.base n hs hs1) ↔
      ∀ i, IsOfFinOrder (r.localTuple (normalTorus hc hv) p i) := by
  obtain ⟨m,hm,h⟩ := r.uniform_index
  refine ⟨m,hm,?_⟩
  intro n ρ s χ hc hρ hs hs1 v hv p
  rw [r.kummer_constant_iff hc hρ hm hs hs1 hv p]
  exact forall_congr' fun i => (h _).symm

end SelectedFrame.Restriction

namespace PolyDisc
variable {n : ℕ} {ρ s : ℝ} (S : Set (Fin n)) (hs : 0 < s) (hsρ : s < ρ)

/-- Fill precisely the punctures in `S`, keeping all other coordinates punctured. -/
def discAt (ρ : ℝ) (i : Fin n) : Set ℂ := {z | ‖z‖ < ρ ∧ (i ∉ S → z ≠ 0)}

abbrev PartialDisc (ρ : ℝ) := ∀ i : Fin n, discAt S ρ i

def inclusion (ρ : ℝ) : C((Fin n → punctured ρ), PartialDisc S ρ) :=
  ⟨fun z i => ⟨(z i).val,(z i).property.2,fun _ => (z i).property.1⟩,by fun_prop⟩

/-- Restrict a family to a nonzero constant in the filled directions. -/
def freeze (hs : 0 < s) (hsρ : s < ρ) : C(PartialDisc S ρ, Fin n → punctured ρ) := by
  classical
  refine ⟨fun z i => if h : i ∈ S then Disc.point hs hsρ else
    ⟨(z i).val,(z i).property.2 h,(z i).property.1⟩,continuous_pi fun i => ?_⟩
  by_cases hi : i ∈ S <;> simp only [hi, ↓reduceDIte] <;> fun_prop

theorem freeze_base : freeze S hs hsρ (inclusion S ρ (base n hs hsρ)) = base n hs hsρ := by
  classical
  funext i
  by_cases h : i ∈ S <;> simp [freeze,h,base,inclusion,Disc.point]

/-- Loops in a partially filled disc are detected by the unfilled coordinates. -/
theorem ext_unfilled (hρ : 0 < ρ) {x : PartialDisc S ρ} {a b : FundamentalGroup _ x}
    (h : ∀ i ∉ S, Path.Homotopic.proj i a.toPath = Path.Homotopic.proj i b.toPath) : a = b := by
  have eq : (fun i => Path.Homotopic.proj i a.toPath) =
      (fun i => Path.Homotopic.proj i b.toPath) := by
    funext i
    by_cases hi : i ∈ S
    · have con : ContractibleSpace (discAt S ρ i) := by
        have hset : discAt S ρ i = ball (0 : ℂ) ρ := by
          ext z; simp [discAt,hi]
        rw [hset]
        exact (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0,mem_ball_self hρ⟩
      exact Subsingleton.elim _ _
    · exact h i hi
  change a.toPath = b.toPath
  exact (Path.Homotopic.pi_proj a.toPath).symm.trans <|
    (congrArg Path.Homotopic.pi eq).trans (Path.Homotopic.pi_proj b.toPath)

theorem inclusion_axis (i : Fin n) (hi : i ∈ S) :
    FundamentalGroup.map (inclusion S ρ) (base n hs hsρ) (axisClass hs hsρ i) = 1 := by
  apply ext_unfilled S (hs.trans hsρ)
  intro k hk
  have e : k ≠ i := by rintro rfl; exact hk hi
  let pr : C(PartialDisc S ρ,discAt S ρ k) := ⟨fun z => z k,continuous_apply k⟩
  have hp : ((axis hs hsρ i).map (inclusion S ρ).continuous).map pr.continuous =
      Path.refl ((inclusion S ρ (base n hs hsρ)) k) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change ((if k = i then Disc.generator hs hsρ else Path.refl (Disc.point hs hsρ)) t).val = _
    rw [ite_eq_right e]
    rfl
  exact congrArg Path.Homotopic.Quotient.mk hp

open Classical in
theorem freeze_axis (i : Fin n) :
    FundamentalGroup.mapOfEq (freeze S hs hsρ) (freeze_base S hs hsρ)
        (FundamentalGroup.map (inclusion S ρ) (base n hs hsρ) (axisClass hs hsρ i)) =
      (if i ∈ S then 1 else axisClass hs hsρ i) := by
  classical
  by_cases hi : i ∈ S
  · rw [inclusion_axis S hs hsρ i hi, map_one, ite_eq_left hi]
  rw [ite_eq_right hi,FundamentalGroup.mapOfEq_apply]
  let p := axis hs hsρ i
  let e := freeze_base S hs hsρ
  have eq : (((p.map (inclusion S ρ).continuous).map (freeze S hs hsρ).continuous).cast
      e.symm e.symm) = p := by
    apply Path.ext
    funext t k
    change freeze S hs hsρ (inclusion S ρ (p t)) k = p t k
    by_cases hk : k ∈ S
    · have hki : k ≠ i := fun h => hi (h ▸ hk)
      change _ = (if k = i then Disc.generator hs hsρ else Path.refl (Disc.point hs hsρ)) t
      rw [ite_eq_right hki]
      simp [freeze,hk]
    · simp [freeze,hk,inclusion]
  exact congrArg Path.Homotopic.Quotient.mk eq

/-- Actual factorisation through the map on fundamental groups of the open inclusion. -/
def Extendible {G : Type} [Group G] (σ : FundamentalGroup _ (base n hs hsρ) →* G) : Prop :=
  ∃ τ : FundamentalGroup _ (inclusion S ρ (base n hs hsρ)) →* G,
    τ.comp (FundamentalGroup.map (inclusion S ρ) (base n hs hsρ)) = σ

theorem extendible_iff_axes {G : Type} [Group G]
    (σ : FundamentalGroup _ (base n hs hsρ) →* G) :
    Extendible S hs hsρ σ ↔ ∀ i ∈ S, σ (axisClass hs hsρ i) = 1 := by
  classical
  constructor
  · rintro ⟨τ,rfl⟩ i hi
    rw [MonoidHom.comp_apply,inclusion_axis S hs hsρ i hi,map_one]
  · intro h
    refine ⟨σ.comp (FundamentalGroup.mapOfEq (freeze S hs hsρ) (freeze_base S hs hsρ)),?_⟩
    apply MonoidHom.ext
    intro γ
    obtain ⟨a,rfl⟩ := exists_zword hs hsρ γ
    rw [map_zword,map_zword]
    congr 1
    funext i
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,freeze_axis]
    split
    · next hi => rw [map_one,h i hi]
    · rfl

/-- The whole local image is finite exactly when each meridian has finite
order. The ambient group need not commute or be finitely generated. -/
theorem finite_iff_axes {G : Type} [Group G]
    (σ : FundamentalGroup _ (base n hs hsρ) →* G) :
    Finite σ.range ↔ ∀ i, IsOfFinOrder (σ (axisClass hs hsρ i)) := by
  classical
  constructor
  · intro h i
    exact σ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (σ.rangeRestrict _))
  · intro h
    let g := fun i : Fin n => σ (axisClass hs hsρ i)
    let C := fun i => Subgroup.zpowers (g i)
    have : ∀ i, Finite (C i) := fun i => Finite.of_equiv _ (finEquivZPowers (h i))
    let f : (∀ i, C i) → G := fun z => (List.ofFn fun i => (z i).val).prod
    have sub : (σ.range : Set G) ⊆ Set.range f := by
      rintro _ ⟨γ,rfl⟩
      obtain ⟨a,rfl⟩ := exists_zword hs hsρ γ
      rw [map_zword]
      exact ⟨fun i => ⟨g i ^ a i,Subgroup.mem_zpowers_iff.mpr ⟨a i,rfl⟩⟩,rfl⟩
    exact ((Set.finite_range f).subset sub).to_subtype

/-- Filling coordinates is surjective on fundamental groups. The explicit
right inverse freezes the filled coordinates at the chosen basepoint. -/
theorem inclusion_surjective : Function.Surjective
    (FundamentalGroup.map (inclusion S ρ) (base n hs hsρ)) := by
  classical
  intro γ
  refine ⟨FundamentalGroup.mapOfEq (freeze S hs hsρ) (freeze_base S hs hsρ) γ,?_⟩
  let x := inclusion S ρ (base n hs hsρ)
  have repr : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = γ :=
    Quotient.exists_rep γ.toPath
  obtain ⟨p,rfl⟩ := repr
  rw [FundamentalGroup.mapOfEq_apply]
  apply ext_unfilled S (hs.trans hsρ)
  intro k hk
  let pr : C(PartialDisc S ρ,discAt S ρ k) := ⟨fun z => z k,continuous_apply k⟩
  let e := freeze_base S hs hsρ
  let q := (p.map (freeze S hs hsρ).continuous).cast e.symm e.symm
  have eq : (q.map (inclusion S ρ).continuous).map pr.continuous = p.map pr.continuous := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (freeze S hs hsρ (p t) k).val = (p t k).val
    simp [freeze,hk]
  exact congrArg Path.Homotopic.Quotient.mk eq

theorem unique_extension_iff_axes {G : Type} [Group G]
    (σ : FundamentalGroup _ (base n hs hsρ) →* G) :
    (∃! τ : FundamentalGroup _ (inclusion S ρ (base n hs hsρ)) →* G,
      τ.comp (FundamentalGroup.map (inclusion S ρ) (base n hs hsρ)) = σ) ↔
      ∀ i ∈ S, σ (axisClass hs hsρ i) = 1 := by
  rw [← extendible_iff_axes]
  refine ⟨fun h => h.exists,?_⟩
  rintro ⟨τ,eq⟩
  refine ⟨τ,eq,fun ψ e => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨δ,rfl⟩ := inclusion_surjective S hs hsρ γ
  exact DFunLike.congr_fun (e.trans eq.symm) δ

end PolyDisc

namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {n : ℕ}

variable {ρ s : ℝ} {m : ℕ} {χ : ℂ × (Fin n → ℂ) → P.O.ratPt}
    (hc : ContinuousOn χ (domain n ρ)) (hρ : 0 < ρ) (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1)

/-- Coordinates which can be filled after eliminating the finite part. -/
def finiteAxes (t : C(Fin n → Circle,P.O.ratPt)) : Set (Fin n) :=
  {i | IsOfFinOrder (r.localTuple t (r.route (t 1)) i)}

theorem finiteAxes_homotopic {t t' : C(Fin n → Circle,P.O.ratPt)} (h : t.Homotopic t') :
    r.finiteAxes t = r.finiteAxes t' := by
  obtain ⟨m,_,eq⟩ := r.uniform_index
  ext i
  exact (eq _).trans ((r.tuple_pow_change h _ _ i m).trans (eq _).symm)

/-- On a genuine stratum the set of directions is intrinsic to the labelled
branches, independent of the transverse equations, radii and access paths. -/
theorem finiteAxes_at (A : BoundaryTori j) {y : T.ratPt}
    (a : Fin n ≃ Scheme.Hom.active y.val.support A.I)
    {t t' : C(Fin n → Circle,P.O.ratPt)}
    (ht : IsNormalTorus j A.I y (fun i => (a i).val) t)
    (ht' : IsNormalTorus j A.I y (fun i => (a i).val) t') : r.finiteAxes t = r.finiteAxes t' := by
  obtain ⟨χ,ρ,hc,v,hv,⟨g⟩,rfl⟩ := ht
  obtain ⟨χ',ρ',hc',v',hv',⟨g'⟩,rfl⟩ := ht'
  exact r.finiteAxes_homotopic (normalTorus_change_chart (A.hs.sncAt _) A.support a
    g g' hc hc' hv hv')

/-- The genuine based action under the power substitution, including all
integer winding numbers, with a canonical choice of access path. -/
def kummerRep : FundamentalGroup _ (PolyDisc.base n hs hs1) →* F.C.loopGroup r.b :=
  (r.monodromy.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (r.route (normalTorus hc (PolyDisc.centre_mem n hρ hm hs hs1) 1))).symm.toMonoidHom).comp
    (FundamentalGroup.mapOfEq (PolyDisc.kummer hc hρ hm) (PolyDisc.kummer_base hc hρ hm hs hs1))

/-- The *largest* set of fillable coordinates at each crossing. Remaining
coordinates may have arbitrary monodromy. The same `m` works on every model. -/
theorem uniform_partial_extension : ∃ m : ℕ, ∃ hm : 0 < m, ∀ {n : ℕ} {ρ s : ℝ}
    {χ : ℂ × (Fin n → ℂ) → P.O.ratPt} (hc : ContinuousOn χ (domain n ρ))
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) {v : ℂ × (Fin n → ℂ)}
    (hv : v ∈ domain n ρ) (S : Set (Fin n)),
    PolyDisc.Extendible S hs hs1 (r.kummerRep hc hρ hm hs hs1) ↔
      S ⊆ r.finiteAxes (normalTorus hc hv) := by
  obtain ⟨m,hm,h⟩ := r.uniform_index
  refine ⟨m,hm,?_⟩
  intro n ρ s χ hc hρ hs hs1 v hv S
  let w := PolyDisc.centre_mem n hρ hm hs hs1
  rw [PolyDisc.extendible_iff_axes, r.finiteAxes_homotopic (normalTorus_homotopic hc hv w),
    Set.subset_def]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  simp only [kummerRep, MonoidHom.comp_apply, PolyDisc.kummer_axis, map_pow]
  exact (h (r.localTuple (normalTorus hc w) (r.route _) i)).symm

section ActualCover
variable {Z : SchFT ℂ} (π : Z ⟶ P.O) (hsρ : s < ρ)

/-- A polydisc mapping anywhere into the actual finite covering. -/
def liftedRep (d : C((Fin n → punctured ρ),Z.ratPt))
    (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) :
    FundamentalGroup _ (PolyDisc.base n hs hsρ) →* F.C.loopGroup r.b :=
  restrictRep r.monodromy ((⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d) p

/-- On the torsion-free reduction already present in the construction,
no further power substitution is necessary, even at mixed crossings. -/
theorem lifted_extension (free : TorsionFreeOn r.monodromy π)
    (d : C((Fin n → punctured ρ),Z.ratPt))
    (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) (S : Set (Fin n)) :
    PolyDisc.Extendible S hs hsρ (r.liftedRep hs π hsρ d p) ↔
      ∀ i ∈ S, IsOfFinOrder (r.liftedRep hs π hsρ d p (PolyDisc.axisClass hs hsρ i)) := by
  rw [PolyDisc.extendible_iff_axes]
  refine forall_congr' fun i => imp_congr_right fun _ => ⟨fun h => ?_,?_⟩
  · rw [h]; exact IsOfFinOrder.one
  · exact free _ p ((PolyDisc.axis hs hsρ i).map d.continuous)

/-- At the same time as the §4.3 avoidance conditions, obtain the joint
extension criterion on every component of one algebraic cover. -/
theorem deep_extension (A : BoundaryTori j) (depth : ℕ) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (Z : SchFT ℂ) (π : Z ⟶ P.O),
      PreservesInertia (matrices A.hs A.support r.monodromy) depth q ∧
      TorsionFreeKernel q ∧ Realizes r.monodromy q π ∧
      ∀ {n : ℕ} {ρ s : ℝ} (hs : 0 < s) (hsρ : s < ρ) (d : C((Fin n → punctured ρ),Z.ratPt))
        (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) (S : Set (Fin n)),
        PolyDisc.Extendible S hs hsρ (r.liftedRep hs π hsρ d p) ↔
          ∀ i ∈ S, IsOfFinOrder (r.liftedRep hs π hsρ d p (PolyDisc.axisClass hs hsρ i)) := by
  obtain ⟨q,Z,π,_,inertia,free,real,tors⟩ := r.deep A.hs A.support depth
    (ofHom (1 : F.C.loopGroup r.b →* Unit))
  exact ⟨q,Z,π,inertia,free,real,fun hs hsρ d p S => r.lifted_extension hs π hsρ tors d p S⟩

end ActualCover

/-- In the selection test only the directions which remain punctured must
have positive weight. At a finite-order axis, even weight zero is allowed. -/
theorem selected_iff_unfilled (A : BoundaryTori j) (i : Fin A.n) :
    i ∈ r.selected A ↔ ∀ c (a : Fin ((A.tori i).k c) → ℕ),
      (∀ k, k ∉ r.finiteAxes ((A.tori i).torus c) → 0 < a k) →
      ¬ IsOfFinOrder (word (r.localTuple ((A.tori i).torus c) (r.route _)) a) := by
  classical
  rw [r.selected_eq_retained, r.retained_iff_infinite A i (fun _ => r.route _)]
  constructor
  · intro h c a ha ht
    let t := (A.tori i).torus c
    let g := r.localTuple t (r.route _)
    let b := fun k => if k ∈ r.finiteAxes t then 1 else a k
    have hb (k) : 0 < b k := by
      unfold b
      split
      · exact Nat.zero_lt_one
      · next hk => exact ha k hk
    obtain ⟨m,_,e⟩ := r.uniform_index
    apply h c b hb
    apply (e (word g b)).mpr
    have eq : word g b ^ m = word g a ^ m := by
      rw [← word_powered g (r.tuple_commute _ _) b m, ← word_powered g (r.tuple_commute _ _) a m]
      unfold word
      congr 2
      funext k
      by_cases hk : k ∈ r.finiteAxes t
      · simp only [(e (g k)).mp hk,one_pow]
      · simp only [b,ite_eq_right hk]
    exact eq.trans ((e _).mp ht)
  · exact fun h c a ha => h c a (fun k _ => ha k)

/-- In particular every representative at a retained prime has a direction
which no finite power can fill. The converse need not hold at crossings. -/
theorem exists_unfilled_of_selected (A : BoundaryTori j) {i : Fin A.n}
    (hi : i ∈ r.selected A) (c : (A.tori i).L) :
    ∃ k, k ∉ r.finiteAxes ((A.tori i).torus c) := by
  by_contra h
  apply (r.selected_iff_unfilled A i).mp hi c (fun _ => 0) (fun k hk => (h ⟨k,hk⟩).elim)
  simp [word,IsOfFinOrder.one]

/-- The all-directions case of `lifted_extension` gives an actual product of
covering spaces on the original domain of the lift, with no power substitution. -/
theorem lifted_constant_iff {Z : SchFT ℂ} (π : Z ⟶ P.O) (free : TorsionFreeOn r.monodromy π)
    (hsρ : s < ρ) (d : C((Fin n → punctured ρ),Z.ratPt))
    (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) :
    ConstantOver r.v ((⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d)
        (PolyDisc.base n hs hsρ) ↔
      ∀ i, IsOfFinOrder (r.liftedRep hs π hsρ d p (PolyDisc.axisClass hs hsρ i)) := by
  have := Disc.pathConnected (hs.trans hsρ)
  have := Disc.locallyPathConnected ρ
  let f := (⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d
  have he : FundamentalGroup.mapOfEq f (x := PolyDisc.base n hs hsρ) rfl =
      FundamentalGroup.map f (PolyDisc.base n hs hsρ) := by
    apply MonoidHom.ext
    intro γ
    rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [r.constant_iff_rep f rfl p,he]
  change r.liftedRep hs π hsρ d p = 1 ↔ _
  rw [PolyDisc.eq_one_iff_axes hs hsρ]
  have e := r.lifted_extension hs π hsρ free d p Set.univ
  rw [PolyDisc.extendible_iff_axes] at e
  simpa only [Set.mem_univ,forall_const] using e

/-- For any map to any sheet of a realization with torsion-free kernel, the
entire local system is constant precisely when its full local image is finite. -/
theorem lifted_constant_iff_finite {Z : SchFT ℂ} {π : Z ⟶ P.O}
    {q : FiniteImage (F.C.loopGroup r.b)} (real : Realizes r.monodromy q π)
    (free : TorsionFreeKernel q) (hsρ : s < ρ) (d : C((Fin n → punctured ρ),Z.ratPt))
    (p : Path r.o (π.pt (d (PolyDisc.base n hs hsρ)))) :
    ConstantOver r.v ((⟨π.pt,π.continuous_pt _⟩ : C(Z.ratPt,P.O.ratPt)).comp d)
        (PolyDisc.base n hs hsρ) ↔ Finite (r.liftedRep hs π hsρ d p).range := by
  have tf := torsionFreeOn_of_realizes real free (𝟙 Z) (Category.id_comp π)
  exact (r.lifted_constant_iff hs π tf hsρ d p).trans (PolyDisc.finite_iff_axes hs hsρ _).symm

end SelectedFrame.Restriction

attribute [local instance] WindowCompletion.inc
namespace PolarizedCover
open FlagIsometry
attribute [local instance] addW modW normV modV finV count flagAction
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} (P : PolarizedCover J)

/-- Fix the actual group once, before choosing a completion or a depth. -/
def windowRestriction (I : ImmersedPatch J) :
    letI := finiteDimensional_real P.b
    (P.boundaryFrame I).Restriction := by
  letI := finiteDimensional_real P.b
  exact Classical.choice (P.boundaryFrame I).has_restriction

/-- Direct entry point for the chosen immersed patch and any SNC completion. -/
theorem windowBoundary_from_monodromy (I : ImmersedPatch J) (W : WindowCompletion I.patch.O) :
    letI := finiteDimensional_real P.b
    W.tori.divisor ((P.windowRestriction I).selected W.tori) = P.windowBoundary I W := by
  let := finiteDimensional_real P.b
  exact (P.windowRestriction I).selected_divisor W.tori

end PolarizedCover

#print axioms SelectedFrame.Restriction.selected_iff_unfilled
#print axioms SelectedFrame.Restriction.exists_unfilled_of_selected
#print axioms SelectedFrame.Restriction.uniform_kummer
#print axioms SelectedFrame.Restriction.finiteAxes_at
#print axioms SelectedFrame.Restriction.uniform_partial_extension
#print axioms SelectedFrame.Restriction.deep_extension
#print axioms SelectedFrame.Restriction.lifted_constant_iff
#print axioms SelectedFrame.Restriction.lifted_constant_iff_finite
#print axioms PolyDisc.unique_extension_iff_axes
#print axioms PolarizedCover.windowBoundary_from_monodromy
end Positive.Active
