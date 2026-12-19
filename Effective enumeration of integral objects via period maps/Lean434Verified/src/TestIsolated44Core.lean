import TestModEnd42
import TestNodeEnd42
import TestWhole43Atlas

/-!
§6.1. Frames on the actual modification. The resolved legs need not be
open maps. We use an open *part* of the image of each open neighbourhood
and the graph refinement of composable pairs, including exceptional points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Transport
variable {G D X I : Type} [Group G] [MulAction G D] [TopologicalSpace X]
    {U : I → Set X} {F : I → X → D}
    {i j k : I} {R : Type} [TopologicalSpace R] {s t : R → X} {r : R}

/-- What an exceptional endpoint must detect. In particular the image need
not be a neighbourhood of the value at the centre. -/
theorem detect (A : chartContinuation G ((U i).domRestrict (F i)))
    (hs : HasOpenImagePart s) {g : G}
    (he : ∀ᶠ y in 𝓝 r, s y ∈ U i ∧ g • F i (s y) = F i (s y)) :
    g ∈ chartFixers G ((U i).domRestrict (F i)) := by
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp he
  obtain ⟨V,vo,⟨x,hx⟩,vs⟩ := hs O op ⟨r,mem⟩
  have z (y) (hy : y ∈ V) : y ∈ U i ∧ g • F i y = F i y := by
    obtain ⟨a,ha,rfl⟩ := vs hy
    exact sub ha
  exact A g (Subtype.val ⁻¹' V) (vo.preimage continuous_subtype_val)
    ⟨⟨x,(z x hx).1⟩,hx⟩ (fun a ha ↦ (z a.val ha).2)

/-- The group element need not be unique. Record both inclusions of
stabilizers, so that the induced *linear equivalence* has the correct target. -/
structure Step (G : Type) [Group G] [MulAction G D] (U : I → Set X) (F : I → X → D)
    (i j : I) where
  g : G
  back : ∀ h ∈ chartFixers G ((U j).domRestrict (F j)),
    g⁻¹ * h * g ∈ chartFixers G ((U i).domRestrict (F i))
  fwd : ∀ h ∈ chartFixers G ((U i).domRestrict (F i)),
    g * h * g⁻¹ ∈ chartFixers G ((U j).domRestrict (F j))

def Step.id (G : Type) [Group G] [MulAction G D] (U : I → Set X) (F : I → X → D)
    (i : I) : Step G U F i i :=
  ⟨1,by simp,by simp⟩

def Step.thenStep (a : Step G U F i j) (b : Step G U F j k) : Step G U F i k :=
  ⟨b.g * a.g,fun h hh ↦ by simpa only [mul_inv_rev,mul_assoc] using a.back _ (b.back h hh),
   fun h hh ↦ by simpa only [mul_inv_rev,mul_assoc] using b.fwd _ (a.fwd h hh)⟩

def Step.matchesAt (a : Step G U F i j) (s t : R → X) (r : R) : Prop :=
  ∀ᶠ y in 𝓝 r, a.g • F i (s y) = F j (t y)

/-- On a resolved arrow even the chart stabilizers, not merely the
point stabilizers, are conjugate. -/
theorem step_of_germ (ho : ∀ i, IsOpen (U i))
    (hF : ∀ i, chartContinuation G ((U i).domRestrict (F i)))
    (cs : Continuous s) (ct : Continuous t) (hs : HasOpenImagePart s) (ht : HasOpenImagePart t)
    (hi : s r ∈ U i) (hj : t r ∈ U j) {g : G}
    (e : ∀ᶠ y in 𝓝 r, g • F i (s y) = F j (t y)) :
    ∃ a : Step G U F i j, a.g = g ∧ a.matchesAt s t r := by
  have h := ((ho i).preimage cs).eventually_mem (x := r) hi
  have l := ((ho j).preimage ct).eventually_mem (x := r) hj
  refine ⟨⟨g,?_,?_⟩,rfl,e⟩
  · intro k hk
    apply detect (r := r) (hF i) hs
    filter_upwards [h,l,e] with y hy hz ey
    refine ⟨hy,?_⟩
    have eq : k • F j (t y) = F j (t y) := hk ⟨t y,hz⟩
    rw [mul_smul,mul_smul,ey,eq,← ey, inv_smul_smul]
  · intro k hk
    apply detect (r := r) (hF j) ht
    filter_upwards [h,l,e] with y hy hz ey
    refine ⟨hz,?_⟩
    have eq : k • F i (s y) = F i (s y) := hk ⟨s y,hy⟩
    rw [mul_smul,mul_smul,← ey,inv_smul_smul,eq]

variable (W M : Type) [AddCommGroup W] [Module ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] [AddCommGroup M] [Module ℝ M]

abbrev Central (G : Type) [Group G] [MulAction G D] [DistribMulAction G W]
    [SMulCommClass G ℝ W] (U : I → Set X) (F : I → X → D) (i : I) :=
  ↥(fibre ℝ W G ((U i).domRestrict (F i)))

/-- Conjugation in the actual chart centralizers. -/
def Step.linear (a : Step G U F i j) : Central W G U F i ≃ₗ[ℝ] Central W G U F j where
  toEquiv := linearCentralTransport (R := ℝ) (V := W) a.g a.back a.fwd
  map_add' := by
    intro u v
    exact Subtype.ext (LinearMap.ext fun x ↦ smul_add a.g (u.val (a.g⁻¹ • x)) (v.val (a.g⁻¹ • x)))
  map_smul' := by
    intro c u
    exact Subtype.ext (LinearMap.ext fun x ↦ smul_comm a.g c (u.val (a.g⁻¹ • x)))

theorem Step.independent (hF : chartContinuation G ((U i).domRestrict (F i)))
    (hs : HasOpenImagePart s) (hi : ∀ᶠ y in 𝓝 r, s y ∈ U i)
    {a b : Step G U F i j} (ha : a.matchesAt s t r) (hb : b.matchesAt s t r) :
    a.linear W = b.linear W := by
  have hh : b.g⁻¹ * a.g ∈ chartFixers G ((U i).domRestrict (F i)) := by
    apply detect (r := r) hF hs
    filter_upwards [hi,ha,hb] with y hy ea eb
    exact ⟨hy,by rw [mul_smul,ea,← eb,inv_smul_smul]⟩
  apply LinearEquiv.ext
  intro u
  exact Subtype.ext (LinearMap.ext fun x ↦ congrFun (conjugateMap_eq hh (T := u.val) u.property) x)

/-- Use a reference frame on *every* chart of the selected rank. Rank is
preserved by every step. Off this clopen union use the trivial representation. -/
def read {Y Z : Type} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (a : Y ≃ₗ[ℝ] Z) : M ≃ₗ[ℝ] M := by
  classical
  exact if i : Nonempty (M ≃ₗ[ℝ] Y) then
    if j : Nonempty (M ≃ₗ[ℝ] Z) then ((Classical.choice i).trans a).trans (Classical.choice j).symm
    else 1 else 1

theorem read_apply {Y Z : Type} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (a : Y ≃ₗ[ℝ] Z) (i : Nonempty (M ≃ₗ[ℝ] Y)) (j : Nonempty (M ≃ₗ[ℝ] Z)) (v : M) :
    Classical.choice j (read M a v) = a (Classical.choice i v) := by
  simp only [read,dite_eq_left i,dite_eq_left j,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

omit [TopologicalSpace X] in
theorem Step.read_id (G : Type) [Group G] [MulAction G D] [DistribMulAction G W]
    [SMulCommClass G ℝ W] (U : I → Set X) (F : I → X → D) (i : I) :
    read M ((Step.id G U F i).linear W) = 1 := by
  classical
  by_cases h : Nonempty (M ≃ₗ[ℝ] Central W G U F i)
  · apply LinearEquiv.ext
    intro v
    apply (Classical.choice h).injective
    rw [read_apply M _ h h]
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (1 : G) • (Classical.choice h v).val ((1 : G)⁻¹ • x) = (Classical.choice h v).val x
    simp
  · simp only [read,dite_eq_right h]

omit [TopologicalSpace X] in
theorem Step.read_mul (a : Step G U F i j) (b : Step G U F j k) :
    read M (b.linear W) * read M (a.linear W) = read M ((a.thenStep b).linear W) := by
  classical
  by_cases hi : Nonempty (M ≃ₗ[ℝ] Central W G U F i)
  · have hj := hi.map (fun e ↦ e.trans (a.linear W))
    have hk := hj.map (fun e ↦ e.trans (b.linear W))
    apply LinearEquiv.ext
    intro v
    apply (Classical.choice hk).injective
    change Classical.choice hk (read M (b.linear W) (read M (a.linear W) v)) = _
    rw [read_apply M _ hj hk,read_apply M _ hi hj,read_apply M _ hi hk]
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change b.g • a.g • (Classical.choice hi v).val (a.g⁻¹ • b.g⁻¹ • x) =
      (b.g * a.g) • (Classical.choice hi v).val ((b.g * a.g)⁻¹ • x)
    rw [mul_inv_rev,mul_smul,mul_smul]
  · have hj : ¬ Nonempty (M ≃ₗ[ℝ] Central W G U F j) :=
      fun h ↦ hi (h.map (fun e ↦ e.trans (a.linear W).symm))
    simp only [read,dite_eq_right hi,dite_eq_right hj,one_mul]

/-- Totalization is used only outside chart overlaps. -/
def mat (G : Type) [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (U : I → Set X) (F : I → X → D) (s t : R → X) (i j : I) (r : R) : M ≃ₗ[ℝ] M := by
  classical
  exact if h : ∃ a : Step G U F i j, a.matchesAt s t r then read M (h.choose.linear W) else 1

theorem mat_eq (ho : ∀ i, IsOpen (U i))
    (hF : ∀ i, chartContinuation G ((U i).domRestrict (F i)))
    (cs : Continuous s) (hs : HasOpenImagePart s) (hi : s r ∈ U i)
    {a : Step G U F i j} (ha : a.matchesAt s t r) :
    mat W M G U F s t i j r = read M (a.linear W) := by
  have e : ∃ b : Step G U F i j, b.matchesAt s t r := ⟨a,ha⟩
  rw [mat,dite_eq_left e,Step.independent W (hF i) hs
    (((ho i).preimage cs).eventually_mem (x := r) hi) e.choose_spec ha]

variable {M}
/-- A matrix is witnessed by an honest change of lift on a neighbourhood. -/
def Carries (G : Type) [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (U : I → Set X) (F : I → X → D) (s t : R → X) (i j : I) (r : R) (d : M ≃ₗ[ℝ] M) : Prop :=
  ∃ a : Step G U F i j, a.matchesAt s t r ∧ d = read M (a.linear W)

variable {W} {a b : M ≃ₗ[ℝ] M}

omit [TopologicalSpace X] in
theorem Carries.mul {u : R → X} (h : Carries W G U F s t i j r a)
    (l : Carries W G U F t u j k r b) : Carries W G U F s u i k r (b * a) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := l
  refine ⟨v.thenStep w,?_,v.read_mul W M w⟩
  filter_upwards [hv,hw] with y hy hz
  change (w.g * v.g) • F i (s y) = _
  rw [mul_smul,hy,hz]

omit [TopologicalSpace X] in
theorem Carries.pull {T : Type} [TopologicalSpace T] {z : T} (p : T → R) (cp : Continuous p)
    (h : Carries W G U F s t i j (p z) a) : Carries W G U F (s ∘ p) (t ∘ p) i j z a := by
  obtain ⟨v,hv,e⟩ := h
  exact ⟨v,cp.continuousAt.eventually hv,e⟩

theorem Carries.eq (h : Carries W G U F s t i j r a) (l : Carries W G U F s t i j r b)
    (hF : ∀ i, chartContinuation G ((U i).domRestrict (F i)))
    (hs : HasOpenImagePart s) (hi : ∀ᶠ y in 𝓝 r, s y ∈ U i) : a = b := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := l
  exact congrArg (read M) (Step.independent W (hF i) hs hi hv hw)

variable (W M)

omit [TopologicalSpace X] in
theorem Carries.unit (G : Type) [Group G] [MulAction G D] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (U : I → Set X) (F : I → X → D) (i : I) (h : s =ᶠ[𝓝 r] t) :
    Carries W G U F s t i i r (1 : M ≃ₗ[ℝ] M) := by
  refine ⟨Step.id G U F i,?_,(Step.read_id W M G U F i).symm⟩
  filter_upwards [h] with y hy
  change (1 : G) • F i (s y) = _
  rw [one_smul,hy]

/-- Analytic input only: chart continuation, local change of lift and
open image parts. No bundle, common basis or arrows on frames as input. -/
structure Leg (G : Type) [Group G] [MulAction G D] (U : I → Set X) (F : I → X → D)
    (s t : R → X) : Prop where
  op : ∀ i, IsOpen (U i)
  cont : ∀ i, chartContinuation G ((U i).domRestrict (F i))
  cs : Continuous s
  ct : Continuous t
  hs : HasOpenImagePart s
  ht : HasOpenImagePart t
  change : ∀ i j r, s r ∈ U i → t r ∈ U j → ∃ g : G, ∀ᶠ y in 𝓝 r, g • F i (s y) = F j (t y)

namespace Leg
variable (L : Leg G U F s t)
include L

theorem carries (hi : s r ∈ U i) (hj : t r ∈ U j) :
    Carries W G U F s t i j r (mat W M G U F s t i j r) := by
  obtain ⟨_,e⟩ := L.change i j r hi hj
  obtain ⟨v,_,hv⟩ := step_of_germ L.op L.cont L.cs L.ct L.hs L.ht hi hj e
  exact ⟨v,hv,mat_eq W M L.op L.cont L.cs L.hs hi hv⟩

theorem continuous [TopologicalSpace (M ≃ₗ[ℝ] M)] (i j : I) :
    ContinuousOn (mat W M G U F s t i j) (s ⁻¹' U i ∩ t ⁻¹' U j) := by
  intro r hr
  obtain ⟨v,hv,e⟩ := L.carries W M hr.1 hr.2
  apply ContinuousAt.continuousWithinAt
  apply (show ContinuousAt (fun _ : R ↦ read M (v.linear W)) r from continuousAt_const).congr_of_eventuallyEq
  filter_upwards [((L.op i).preimage L.cs).eventually_mem hr.1,
    (show ∀ᶠ y in 𝓝 r, v.g • F i (s y) = F j (t y) from hv).eventually_nhds] with w hw he
  exact mat_eq W M L.op L.cont L.cs L.hs hw (a := v) he

theorem unit (hi : s r ∈ U i) (h : s =ᶠ[𝓝 r] t) : mat W M G U F s t i i r = 1 := by
  have hj : t r ∈ U i := h.eq_of_nhds ▸ hi
  exact (L.carries W M hi hj).eq (Carries.unit W M G U F i h) L.cont L.hs
    (((L.op i).preimage L.cs).eventually_mem hi)

theorem change_square (O : Leg G U F id id) (i j i' j' : I) (r : R)
    (hi : s r ∈ U i) (hj : t r ∈ U j) (hi' : s r ∈ U i') (hj' : t r ∈ U j') :
    mat W M G U F s t i' j' r * mat W M G U F id id i i' (s r) =
    mat W M G U F id id j j' (t r) * mat W M G U F s t i j r := by
  have l := Carries.pull s L.cs (O.carries W M (r := s r) hi hi')
  have u := Carries.pull t L.ct (O.carries W M (r := t r) hj hj')
  exact (l.mul (L.carries W M hi' hj')).eq ((L.carries W M hi hj).mul u)
    L.cont L.hs (((L.op i).preimage L.cs).eventually_mem hi)

/-- Composition only after pullback to the true graph refinement. -/
theorem comp {N : Type} [TopologicalSpace N] {p q d : N → R}
    (cp : Continuous p) (cq : Continuous q) (cd : Continuous d)
    (left : s ∘ p = s ∘ d) (middle : t ∘ p = s ∘ q) (right : t ∘ q = t ∘ d)
    (hs : HasOpenImagePart (s ∘ d)) (z : N) (i j k : I)
    (hi : s (p z) ∈ U i) (hj : t (p z) ∈ U j) (hk : t (q z) ∈ U k) :
    mat W M G U F s t j k (q z) * mat W M G U F s t i j (p z) =
      mat W M G U F s t i k (d z) := by
  have hq : s (q z) ∈ U j := (show t (p z) = s (q z) from congrFun middle z) ▸ hj
  have h₁ : s (d z) ∈ U i := (show s (p z) = s (d z) from congrFun left z) ▸ hi
  have h₂ : t (d z) ∈ U k := (show t (q z) = t (d z) from congrFun right z) ▸ hk
  have l := Carries.pull p cp (z := z) (L.carries W M hi hj)
  have m := Carries.pull q cq (z := z) (L.carries W M hq hk)
  rw [left,middle] at l
  rw [right] at m
  exact (l.mul m).eq (Carries.pull d cd (L.carries W M h₁ h₂)) L.cont hs
    (((L.op i).preimage (L.cs.comp cd)).eventually_mem (x := z) h₁)

end Leg
end Transport

/-! ## A finite quotient with algebraic transition maps on the resolved arrows -/
section Algebraize
variable {X R : SchFT ℂ} {s t : R ⟶ X} {Y : SchFT ℂ} {q : Y ⟶ X}

/-- Composition is tested on the actual second nerve refinement, not on
an invented multiplication on the resolution of the arrows. -/
structure Nerve (s t : R ⟶ X) where
  units : Set R.ratPt
  hasUnit : ∀ x : X.ratPt, ∃ r ∈ units, s.pt r = x ∧ t.pt r = x
  same : ∀ r ∈ units, s.pt r = t.pt r
  pairs : Type
  fst : pairs → R.ratPt
  snd : pairs → R.ratPt
  mul : pairs → R.ratPt
  middle : ∀ z, t.pt (fst z) = s.pt (snd z)
  left : ∀ z, s.pt (mul z) = s.pt (fst z)
  right : ∀ z, t.pt (mul z) = t.pt (snd z)

/-- This includes the algebraic isomorphism on *each* test scheme over
resolved arrows. Equality of the composites is also scheme theoretic, even
for nonreduced tests. -/
structure ArrowLaws44 (N : Nerve s t) (q : Y ⟶ X) (act : R.ratPt → Y.ratPt → Y.ratPt) : Prop where
  continuous : Continuous (fun p : {p : R.ratPt × Y.ratPt // s.pt p.1 = q.pt p.2} ↦
    act p.val.1 p.val.2)
  target : ∀ r y, s.pt r = q.pt y → q.pt (act r y) = t.pt r
  unit : ∀ r ∈ N.units, ∀ y, s.pt r = q.pt y → act r y = y
  comp : ∀ z y, s.pt (N.fst z) = q.pt y →
    act (N.snd z) (act (N.fst z) y) = act (N.mul z) y
  bij : ∀ r, BijOn (act r) (q.pt ⁻¹' {s.pt r}) (q.pt ⁻¹' {t.pt r})

namespace ArrowLaws44
variable {N : Nerve s t} {act : R.ratPt → Y.ratPt → Y.ratPt} (A : ArrowLaws44 N q act)
    [Etale q.hom] [IsSeparated q.hom] {P : SchFT ℂ}

/-- Fullness over arbitrary test schemes; no affineness of the resolution. -/
theorem lifts (r : P ⟶ R) (l : P ⟶ Y) (h : l ≫ q = r ≫ s) (A : ArrowLaws44 N q act) :
    ∃! u : P ⟶ Y, u ≫ q = r ≫ t ∧ ∀ x : P.ratPt, u.pt x = act (r.pt x) (l.pt x) := by
  have e (x : P.ratPt) : s.pt (r.pt x) = q.pt (l.pt x) := by
    rw [← SFT.pt_comp,← SFT.pt_comp,h]
  have hc := A.continuous.comp (((r.continuous_pt s₀).prodMk (l.continuous_pt s₀)).subtype_mk e)
  obtain ⟨u,hu,hx⟩ := ret_full (r ≫ t) q (fun x ↦ act (r.pt x) (l.pt x)) hc
    (fun x ↦ by rw [SFT.pt_comp,A.target _ _ (e x)])
  exact ⟨u,⟨hu,hx⟩,fun v hv ↦ ret_faithful q v u (hv.1.trans hu.symm)
    (fun x ↦ (hv.2 x).trans (hx x).symm)⟩

def lift (r : P ⟶ R) (l : P ⟶ Y) (h : l ≫ q = r ≫ s) : P ⟶ Y :=
  (A.lifts r l h).exists.choose

theorem spec (r : P ⟶ R) (l : P ⟶ Y) (h : l ≫ q = r ≫ s) :
    A.lift r l h ≫ q = r ≫ t ∧ ∀ x : P.ratPt, (A.lift r l h).pt x = act (r.pt x) (l.pt x) :=
  (A.lifts r l h).exists.choose_spec

theorem lift_comp (r u v : P ⟶ R) (l : P ⟶ Y) (hl : l ≫ q = r ≫ s)
    (mid : r ≫ t = u ≫ s) (src : v ≫ s = r ≫ s) (tgt : v ≫ t = u ≫ t)
    (z : ∀ x : P.ratPt, ∃ w, N.fst w = r.pt x ∧ N.snd w = u.pt x ∧ N.mul w = v.pt x) :
    A.lift u (A.lift r l hl) ((A.spec r l hl).1.trans mid) =
      A.lift v l (hl.trans src.symm) := by
  apply ret_faithful q
  · rw [(A.spec _ _ _).1,(A.spec _ _ _).1,tgt]
  · intro x
    rw [(A.spec _ _ _).2,(A.spec _ _ _).2,(A.spec _ _ _).2]
    obtain ⟨w,hw,hu,hv⟩ := z x
    rw [← hw,← hu,← hv]
    apply A.comp
    rw [hw,← SFT.pt_comp,← SFT.pt_comp,hl]

theorem lift_unit (r : P ⟶ R) (l : P ⟶ Y) (h : l ≫ q = r ≫ s)
    (hu : ∀ x : P.ratPt, r.pt x ∈ N.units) (he : r ≫ t = r ≫ s) : A.lift r l h = l := by
  apply ret_faithful q
  · rw [(A.spec _ _ _).1,h,he]
  · intro x
    rw [(A.spec _ _ _).2]
    exact A.unit _ (hu x) _ (by rw [← SFT.pt_comp,← SFT.pt_comp,h])
end ArrowLaws44

/-- The chosen local frames are retained, so a finite étale morphism cannot
satisfy this statement merely by being an unrelated trivial cover. -/
structure Realization (N : Nerve s t) {J G E : Type} [Group G] {H : Subgroup G}
    {U : J → Set X.ratPt} {u : ∀ i, U i → E} {a : G → E → E} {L : R.ratPt → E → E}
    (C : RetFrameCoord U u s.pt t.pt a L H) (φ : FiniteImage H) [TopologicalSpace φ.carrier] where
  Z : FiberBundleCore J X.ratPt φ.carrier
  base : Z.baseSet = U
  coord : ∀ i j x y, Z.coordChange i j x y = φ.map (C.tr i j x) * y
  Y : SchFT ℂ
  q : Y ⟶ X
  finite : IsFinite q.hom
  etale : Etale q.hom
  onto : Surjective q.hom
  d : Z.TotalSpace ≃ₜ Y.ratPt
  proj : ∀ z, q.pt (d z) = Z.proj z
  laws : ArrowLaws44 N q (modelArrow Z s.pt t.pt (fun i j r ↦ φ.map (C.ar i j r)) d)

end Algebraize
end Positive.TheoremSix.Isolated.Frame44
