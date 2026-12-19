import DengGradingTop
import DengDetExtension
import DengTensorInclusion
import DengPowerBig
import DengChangeRadius
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-! # Transport into the actual highest Hodge summand

For a line `H → A` mapping to an algebraic prolongation, keep the given map
when changing its target. An open or generic isomorphism alone need not extend:
we either test the generic coefficient at the DVRs or compare marked frames.
No Higgs map or positivity hypothesis on a terminal determinant is used here.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.TopIdentify
open MetricCocycle TorsionDet
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

section Algebraic
variable {X : Scheme.{0}} [IsIntegral X] {U V : ModSh.{0,0,0} X.𝒪} {A H : X.Line}
local notation "η" => genericPoint X

/-- A single generic coefficient detects maps from a line into a bundle. -/
theorem ext_generic (hU : U.VB) {j k : A.toMod.Hom U}
    (he : ModSh.lineCoeff j η = ModSh.lineCoeff k η) : j = k := by
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun a ↦ ?_)
  have hx : ModSh.lineCoeff j x = ModSh.lineCoeff k x :=
    (hU.twist A⁻¹ x).eq_of_generic (ModSh.twRegOn_lineCoeff j (Set.mem_univ x))
      (ModSh.twRegOn_lineCoeff k (Set.mem_univ x)) he
  rw [← ModSh.lineCoeff_apply, ← ModSh.lineCoeff_apply, hx]

theorem generic_ne (hU : U.VB) {j : A.toMod.Hom U} (hj : j ≠ 0) :
    ModSh.lineCoeff j η ≠ 0 := fun hz ↦ hj (ext_generic hU hz)

/-- The target need not be locally free. A nonzero generic projection of the
prolongation suffices. This is injectivity of stalks, not of residual fibres. -/
theorem transport_generic (i : H.toMod.Hom A.toMod) (hi : i ≠ 0)
    (j : A.toMod.Hom U) (hj : ModSh.lineCoeff j η ≠ 0) :
    j.comp i ≠ 0 ∧ ∀ x, Injective (j.comp i x) := by
  have h := line_injective j hj
  constructor
  · intro he
    apply hi
    refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun a ↦ h x ?_)
    change j x (i x a) = j x 0
    rw [map_zero]
    exact congrArg (fun g ↦ g.stalk x a) he
  · exact fun x ↦ (h x).comp (line_injective i (generic_ne A.vb hi) x)

theorem transport (hU : U.VB) (i : H.toMod.Hom A.toMod) (hi : i ≠ 0)
    (j : A.toMod.Hom U) (hj : j ≠ 0) :
    j.comp i ≠ 0 ∧ ∀ x, Injective (j.comp i x) :=
  transport_generic i hi j (generic_ne hU hj)

omit [IsIntegral X] in
/-- An identification preserves the actual input morphism, even over a
nonintegral scheme and with an arbitrary source. -/
theorem transport_equiv (e : A.toMod.Equiv U) {i : V.Hom A.toMod} (hi : i ≠ 0) :
    e.toHom.comp i ≠ 0 := by
  intro he
  apply hi
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun a ↦ ?_)
  apply (e x).map_eq_zero_iff.mp
  exact congrArg (fun g ↦ g.stalk x a) he

/-- The local ranks of a bundle on an integral scheme are determined at the
single generic point. In rank one we construct a representing line. -/
theorem exists_line (hU : U.VB) (hr : genericRank U = 1) :
    ∃ B : X.Line, Nonempty (B.toMod.Equiv U) := by
  apply ModSh.exists_lineBundle_iff.mpr
  intro x
  obtain ⟨ι, hι, h⟩ := hU x
  let := Fintype.ofFinite ι
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨b⟩ := ((genericGen x).mem_of_nhds h.eventually).exists_basis
  exact h.reindex (Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans
    (hr.trans Fintype.card_unit.symm)))

/-- This is a representative of the given bundle, not a replacement graded piece. -/
def representative (hU : U.VB) (hr : genericRank U = 1) : X.Line :=
  (exists_line hU hr).choose

def realization (hU : U.VB) (hr : genericRank U = 1) :
    (representative hU hr).toMod.Equiv U :=
  Classical.choice (exists_line hU hr).choose_spec

/-- Generic regularity test on the Hom bundle; the twist is essential even
though its abstract stalk at the generic point has the same carrier as `U`. -/
def RegularDVR (A : X.Line) (U : ModSh.{0,0,0} X.𝒪) (v : U η) : Prop :=
  ∀ x, IsDiscreteValuationRing (X.Os x) →
    v ∈ Set.range ((genericGen x).actMod (U.twist A⁻¹))

theorem regularDVR_of_hom (j : A.toMod.Hom U) : RegularDVR A U (ModSh.lineCoeff j η) := by
  intro x _
  exact ⟨ModSh.lineCoeff j x,
    (genericGen x).actMod_regAt (ModSh.twRegOn_lineCoeff j (Set.mem_univ x))⟩

/-- A necessary and sufficient divisorial test, with the prescribed generic
value and uniqueness. No compactness or projectivity is needed. -/
theorem extend_iff (hU : U.VB) (hn : ∀ x, IsNoetherianRing (X.Os x))
    (hc : ∀ x, IsIntegrallyClosed (X.Os x)) (v : U η) :
    RegularDVR A U v ↔ ∃! j : A.toMod.Hom U, ModSh.lineCoeff j η = v := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := (hU.twist A⁻¹).exists_of_dvr hn hc v h
    let j : A.toMod.Hom U := ModSh.homOfLine s hs
    have hj : ModSh.lineCoeff j η = v := (one_smul (X.𝒪 η) (s η)).trans he
    exact ⟨j,hj,fun k hk ↦ ext_generic hU (hk.trans hj.symm)⟩
  · rintro ⟨j,rfl,_⟩
    exact regularDVR_of_hom j

variable {l : ℕ} (Q : Fin (l+2) → ModSh.{0,0,0} X.𝒪) (e : V.Equiv (ModSh.pi Q))
local notation "t" => Fin.last (l+1)

/-- Projection of an ambient algebraic marking to the true highest block.
No vanishing of lower coordinates or local splitting of this map is required. -/
def project (j : A.toMod.Hom V) : A.toMod.Hom (Q t) :=
  (ModSh.proj Q t).comp (e.toHom.comp j)

theorem initial_of_projection (i : H.toMod.Hom A.toMod) (hi : i ≠ 0) (j : A.toMod.Hom V)
    (hj : e η (ModSh.lineCoeff j η) t ≠ 0) :
    (project Q e j).comp i ≠ 0 ∧ ∀ x, Injective ((project Q e j).comp i x) :=
  transport_generic i hi (project Q e j) hj

/-- It even suffices for the image line to be generically pure of highest
degree: purity on closed fibres is not an input. -/
theorem initial_of_pure (hV : V.VB) (i : H.toMod.Hom A.toMod) (hi : i ≠ 0)
    (j : A.toMod.Hom V) (hj : j ≠ 0)
    (hp : ∀ k, k ≠ t → e η (ModSh.lineCoeff j η) k = 0) :
    (project Q e j).comp i ≠ 0 ∧ ∀ x, Injective ((project Q e j).comp i x) := by
  apply initial_of_projection Q e i hi j
  intro hz
  apply generic_ne hV hj
  apply (e η).map_eq_zero_iff.mp
  funext k
  by_cases hk : k = t
  · subst k; exact hz
  · exact hp k hk

end Algebraic

section Divisorial
variable {X : Scheme.{0}} [IsIntegral X] {U V : ModSh.{0,0,0} X.𝒪} {A H : X.Line}
    {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π]
local notation "η" => genericPoint X

include π in
/-- Extend the specified generic comparison to a stalkwise monomorphism.
The codomain may have arbitrary rank. -/
theorem inclusion_of_dvr (hU : U.VB) (v : U η) (hv : v ≠ 0) (h : RegularDVR A U v) :
    ∃ j : A.toMod.Hom U, ModSh.lineCoeff j η = v ∧ j ≠ 0 ∧ ∀ x, Injective (j x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨j,hj,_⟩ := (extend_iff hU
    (fun x ↦ (inferInstance : IsNoetherianRing (X.presheaf.stalk x)))
    (normal_of_smooth π) v).mp h
  have hne : ModSh.lineCoeff j η ≠ 0 := hj ▸ hv
  exact ⟨j,hj,fun he ↦ hne (by rw [he]; rfl),line_injective j hne⟩

/-- Scalar in the generic raw gauges of the two line bundles. -/
def scalar (i : H.toMod.Hom A.toMod) : X.𝒪 η := ModSh.lineCoeff i η

include π in
/-- Test only the *composite* at divisors. The generic comparison `v` may
have poles cancelled by the zeros of the actual initial map `i`. -/
theorem initial_of_dvr (hU : U.VB) (i : H.toMod.Hom A.toMod) (hi : i ≠ 0)
    (v : U η) (hv : v ≠ 0)
    (h : RegularDVR H U (scalar i • v)) :
    ∃ j : H.toMod.Hom U, ModSh.lineCoeff j η = scalar i • v ∧
      j ≠ 0 ∧ ∀ x, Injective (j x) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  have hs : scalar i ≠ 0 := generic_ne A.vb hi
  exact inclusion_of_dvr π hU _ (smul_ne_zero hs hv) h

include π in
/-- Highest-block interface. The total splitting gives local freeness;
check only the top coordinate of the rescaled rational vector at the DVRs. -/
theorem top_of_dvr {l : ℕ} (Q : Fin (l+2) → ModSh.{0,0,0} X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi Q))
    (i : H.toMod.Hom A.toMod) (hi : i ≠ 0) (v : Q (Fin.last (l+1)) η) (hv : v ≠ 0)
    (h : RegularDVR H (Q (Fin.last (l+1))) (scalar i • v)) :
    ∃ j : H.toMod.Hom (Q (Fin.last (l+1))),
      ModSh.lineCoeff j η = scalar i • v ∧ j ≠ 0 ∧ ∀ x, Injective (j x) :=
  initial_of_dvr π (vb_of_split hV e _) i hi v hv h

end Divisorial

section Growth
variable {Y : SchFT ℂ} {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ}
    {A B : Y.X.Line} {f g : Off D → ℂ} {V W : Set Y.ratPt}

/-- A target frame need not have slow growth. Only its reciprocal length
needs a bound strictly below a first pole, for one equation per centre. -/
def Lower (D : Set Y.X) (V : Set Y.ratPt) (r : Off D → ℝ) : Prop :=
  ∀ y ∈ V, y.val.support ∈ D → ∃ (a : Equation D y) (α C : ℝ), α < 1 ∧ 0 < C ∧
    ∀ᶠ p in punct D y, (r p)⁻¹ ≤ C * a.radius p.val ^ (-α)

theorem lower_of_adapted (hD : SNC Y.π D) {r : Off D → ℝ} (h : Adapted D V r) :
    Lower D V r := by
  intro y hy hd
  obtain ⟨a⟩ := equation_exists hD.isCartier y
  exact ⟨a,(h y hy hd a).2⟩

theorem belowPole_of_lower (hD : IsClosed D) (hw : ∀ p, 0 < w p)
    {u v : (HolSheaf (Off D)).Rawˣ}
    (hu : ∀ p : Off D, p.val ∈ V → L.RegAt p u)
    (hv : ∀ p : Off D, p.val ∈ W → L.RegAt p v)
    (ha : Upper D V (length w u)) (hb : Lower D W (length w v)) :
    ExtendCocycle.BelowPole D (V ∩ W) (vals u.val / vals v.val) := by
  intro y hy b
  let c := vals u.val / vals v.val
  by_cases hd : y.val.support ∈ D
  · obtain ⟨a,α,B,hα,hB,hb'⟩ := hb y hy.2 hd
    obtain ⟨A,hA,ha'⟩ := ha y hy.1 hd a ((1 - α)/2) (half_pos (sub_pos.mpr hα))
    have h : ∀ᶠ p in punct D y, ‖c p‖ ≤ B * A * a.radius p.val ^ (-(α + (1 - α)/2)) := by
      filter_upwards [hb',ha',(punct_val D y).eventually (a.pos hD)] with p hp hq hr
      have hvp := norm_pos_iff.mpr (vals_ne v p)
      have he : ‖c p‖ = (length w v p)⁻¹ * length w u p := by
        have hw' := hw p
        dsimp only [c,Pi.div_apply,MetricCocycle.length]
        rw [norm_div]; field_simp
      rw [he]
      have hn : 0 ≤ length w u p := mul_nonneg (norm_nonneg _) (hw p).le
      refine (mul_le_mul hp hq hn ((inv_nonneg.mpr (mul_pos hvp (hw p)).le).trans hp)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add hr, neg_add]
    obtain ⟨C,hC,hc⟩ := offOn_subpolar_change hD a b (f := fun p : OffOn D (V ∩ W) => ‖c p.val‖)
      (mul_pos hB hA) ((punctOn_val D y (V ∩ W)).eventually h)
    exact ⟨α + (1 - α)/2,C,by linarith only [hα],hC,hc⟩
  · let p : Off D := ⟨y,hd⟩
    have hh : HolAt c p := holAt_ratio (hu p hy.1) (hv p hy.2)
    have ht : Tendsto (fun q : OffOn D (V ∩ W) => q.val) (punctOn D y (V ∩ W)) (𝓝 p) :=
      tendsto_subtype_rng.mpr ((punct_nhds D y).comp (punctOn_val D y _))
    refine ⟨0,‖c p‖ + 1,zero_lt_one,by positivity,?_⟩
    filter_upwards [ht.eventually (hh.continuousAt.norm.eventually (gt_mem_nhds
      (lt_add_one ‖c p‖)))] with q hq
    rw [neg_zero,Real.rpow_zero,mul_one]
    exact le_of_lt hq

/-- Extend the specified quotient of markings, not an arbitrary section of
an effective line. No inverse bound on the source is used. -/
theorem compare_lower (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hu : Presents D L A f (fun V u => Upper D V (length w u)))
    (hv : Presents D L B g (fun V u => Lower D V (length w u))) :
    ∃! s, (Y.holLine cxPt (B / A)).Reg s ∧ ∀ p : Off D, vals s p.val = f p / g p := by
  apply ProlongSection.extend hD _ (fun p => f p / g p)
  intro y
  obtain ⟨V,a,u,ho,hy,ha,hu',had⟩ := hu y
  obtain ⟨W,b,t,ho',hy',hb,ht',hbd⟩ := hv y
  refine ⟨V ∩ W,b * a⁻¹,vals u.val / vals t.val,ho.inter ho',⟨hy,hy'⟩,?_,?_,
    belowPole_of_lower hD.isClosed hw (L := L) (fun p hp => (hu' p hp).1)
      (fun p hp => (ht' p hp).1) had hbd⟩
  · intro z hz
    rw [div_eq_mul_inv,map_mul,map_inv]
    exact (hb z hz.2).mul (ha z hz.1).inv
  · intro p hp
    refine ⟨holAt_ratio (hu' p hp.1).1 (ht' p hp.2).1,?_⟩
    rw [Pi.div_apply,(hu' p hp.1).2,(ht' p hp.2).2,Units.val_mul,map_mul,vals_inv,
      Pi.mul_apply,Pi.inv_apply]
    have h1 := vals_ne a p.val
    have h2 := vals_ne b p.val
    have h3 := hv.ne p
    field_simp

end Growth

section Marking
variable {Y : SchFT ℂ} [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ} {A B H : Y.X.Line}
    {U V : ModSh.{0,0,0} Y.X.𝒪} {f g : Off D → ℂ}

omit [IsIntegral Y.X] in
/-- For identification (not just inclusion), adapted markings on both
sides suffice; they need not have the same comparison factor. -/
theorem equiv_of_markings (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hA : Prolongs D L w A) (hB : Prolongs D L w B) (e : B.toMod.Equiv U) :
    Nonempty (A.toMod.Equiv U) := by
  obtain ⟨j⟩ := LineBundle.isomorphic_iff_equiv.mp (Prolongs.unique hD hw hA hB)
  exact ⟨j.trans e⟩

/-- On a rank-one highest block there is no need to supply a representing
line, a global equivalence to the prolongation or a new initial morphism. -/
theorem top_of_markings {l : ℕ} (Q : Fin (l+2) → ModSh.{0,0,0} Y.X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi Q)) (hr : genericRank (Q (Fin.last (l+1))) = 1)
    (hD : SNC Y.π D) (hw : ∀ p, 0 < w p) (hA : Prolongs D L w A)
    (hQ : Prolongs D L w (representative (vb_of_split hV e _) hr))
    (i : H.toMod.Hom A.toMod) (hi : i ≠ 0) :
    ∃ j : A.toMod.Equiv (Q (Fin.last (l+1))), j.toHom.comp i ≠ 0 ∧
      ∀ x, Injective (j.toHom.comp i x) := by
  obtain ⟨j⟩ := equiv_of_markings hD hw hA hQ (realization (vb_of_split hV e _) hr)
  exact ⟨j,transport_equiv j hi,fun x ↦ (j x).injective.comp (line_injective i (generic_ne A.vb hi) x)⟩

/-- A comparison with the prescribed analytic coefficients, invertible at
all interior complex points' supports but possibly vanishing on the boundary. -/
theorem inclusion_of_lower (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hu : Presents D L A f (fun V u => Upper D V (length w u)))
    (hv : Presents D L B g (fun V u => Lower D V (length w u))) :
    ∃ j : A.toMod.Hom B.toMod, j ≠ 0 ∧ (∀ x, Injective (j x)) ∧
      ∀ p : Off D, Bijective (j p.val.val.support) ∧
        vals ((Y.π.anHolMap cxPt).rawMap (ModSh.lineCoeff j)) p.val = f p / g p := by
  obtain ⟨s,⟨hs,he⟩,_⟩ := compare_lower hD hw hu hv
  obtain ⟨a,ha,eq⟩ := ProlongSection.descend _ s hs
  have unit (p : Off D) : IsUnit (a p.val.val.support) := by
    apply isUnit_alg Y cxPt _ p.val (specializes_refl _) ha
    rw [eq]; exact vals_isUnit.mp (by rw [he]; exact div_ne_zero (hu.ne p) (hv.ne p))
  rw [div_eq_mul_inv,mul_comm] at ha
  let j : A.toMod.Hom B.toMod := ModSh.homOfLine a (fun x _ => ha x)
  have hj : (ModSh.lineCoeff j : Y.X.Raw) = a := by
    funext x
    change (1 : Y.X.Os x) * a x = a x
    exact one_mul _
  have hn : j ≠ 0 := by
    obtain ⟨p⟩ := MetricCocycle.exists_off hD
    intro hz
    apply (unit p).ne_zero
    rw [← hj,hz]; rfl
  have inj := line_injective j (generic_ne B.vb hn)
  refine ⟨j,hn,inj,fun p => ⟨⟨inj _,?_⟩,by rw [hj,eq,he]⟩⟩
  change ∀ b : Y.X.Os p.val.val.support, ∃ c : Y.X.Os p.val.val.support,
    c * a p.val.val.support = b
  intro b
  obtain ⟨u,hu'⟩ := unit p
  refine ⟨b * (u⁻¹).val,?_⟩
  rw [← hu',mul_assoc,Units.inv_mul,mul_one]

/-- To transport an initial arrow to a rank-one top block it suffices to
control the *inverse* length of its marked frames. In contrast to
`top_of_markings`, no global isomorphism is asserted. -/
theorem top_of_lower {l : ℕ} (Q : Fin (l+2) → ModSh.{0,0,0} Y.X.𝒪)
    (hV : V.VB) (e : V.Equiv (ModSh.pi Q)) (hr : genericRank (Q (Fin.last (l+1))) = 1)
    (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hu : Presents D L A f (fun W u => Upper D W (length w u)))
    (hv : Presents D L (representative (vb_of_split hV e _) hr) g
      (fun W u => Lower D W (length w u)))
    (i : H.toMod.Hom A.toMod) (hi : i ≠ 0) :
    ∃ j : A.toMod.Hom (Q (Fin.last (l+1))), j.comp i ≠ 0 ∧ (∀ x, Injective (j.comp i x)) ∧
      ∀ p : Off D, Bijective (j p.val.val.support) := by
  obtain ⟨j,hj,_,hb⟩ := inclusion_of_lower hD hw hu hv
  let E := realization (vb_of_split hV e _) hr
  have h := transport (vb_of_split hV e _) i hi (E.toHom.comp j) (transport_equiv E hj)
  exact ⟨_,h.1,h.2,fun p => (E _).bijective.comp (hb p).1⟩

end Marking
end Positive.Active.Deng.TopIdentify
end
