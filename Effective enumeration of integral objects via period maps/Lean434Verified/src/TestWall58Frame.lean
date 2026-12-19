import TestWall58Support
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

/-! A local equation for a Weil divisor trivialises the actual order-defined
sheaf. Surjectivity uses normality, not just the bound at the closed point. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
variable (V : ComplexVariety) (hn : V.IsNormal) (D : WeilDivisor V.scheme)

def HasEquations (D : WeilDivisor V.scheme) : Prop :=
  ∀ x : V.scheme, ∃ U : V.scheme.Opens, x ∈ U ∧ ∃ f : V.scheme.functionFieldˣ,
    ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord (f : V.scheme.functionField) E.1 = D E

variable (U : V.scheme.Opens) (f : V.scheme.functionFieldˣ)
  (he : ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord (f : V.scheme.functionField) E.1 = D E)

include he in
lemma gen_mem (x : V.scheme) (hx : x ∈ U) :
    (f.val)⁻¹ ∈ divSub V hn D x := by
  rw [mem_stalk_iff]
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  right
  intro E eq
  rw [← he E (eq.symm ▸ hy), ord_inv V.scheme _ f.ne_zero, neg_add_cancel]

include he in
lemma gen_span (x : V.scheme) (hx : x ∈ U) (a : V.scheme.functionField)
    (ha : a ∈ divSub V hn D x) :
    ∃ b : V.scheme.presheaf.stalk x, b • (f.val)⁻¹ = a := by
  by_cases hz : a = 0
  · exact ⟨0, (zero_smul _ _).trans hz.symm⟩
  obtain ⟨W,hxW,hW⟩ := TopSite.exists_open_forall
    (((mem_stalk_iff V hn D x a).mp ha).and (TopSite.eventually_mem hx))
  let : Nonempty W := ⟨⟨x,hxW⟩⟩
  have hreg (y : V.scheme) (hy : y ∈ W) (hc : Order.coheight y = 1) :
      0 ≤ V.scheme.ord (a * f.val) y := by
    have hb := (hW y hy).1.resolve_left hz ⟨y,hc⟩ rfl
    rw [V.scheme.ord_mul hz f.ne_zero, he ⟨y,hc⟩ (hW y hy).2]
    exact hb
  obtain ⟨s,hs⟩ := exists_section_of_ord_nonneg V.scheme hn W (a*f.val)
    (mul_ne_zero hz f.ne_zero) hreg
  change V.scheme.germToFunctionField W s = a*f.val at hs
  refine ⟨V.scheme.presheaf.germ W x hxW s, ?_⟩
  rw [Algebra.smul_def, V.scheme.algebraMap_germ_eq_germToFunctionField hxW s, hs,
    mul_inv_cancel_right₀ f.ne_zero]

include he in
lemma local_basis (x : V.scheme) (hx : x ∈ U)
    (v : divMod V hn D x) (hv : v.val = f.val⁻¹) :
    Function.Bijective (LinearMap.toSpanSingleton (V.scheme.𝒪 x) (divMod V hn D x) v) := by
  let w : V.scheme.functionField := v.val
  have ew : w = f.val⁻¹ := hv
  have inj : Function.Injective (fun a : V.scheme.presheaf.stalk x ↦ a • w) := by
    intro a b h
    change a • w = b • w at h
    rw [ew, Algebra.smul_def, Algebra.smul_def] at h
    exact IsFractionRing.injective (V.scheme.presheaf.stalk x) V.scheme.functionField
      (mul_right_cancel₀ (inv_ne_zero f.ne_zero) h)
  constructor
  · intro a b h
    exact inj (congrArg (fun z : divMod V hn D x ↦ z.val) h)
  · intro a
    obtain ⟨b,hb⟩ := gen_span V hn D U f he x hx a.val a.property
    refine ⟨b, Subtype.ext ?_⟩
    change b • w = _
    rw [ew]; exact hb

include he in
lemma trivialize : (divMod V hn D).FreeOn (U : Set V.scheme) Unit := by
  classical
  let w : V.scheme.functionField := f.val⁻¹
  let s : (divMod V hn D).Raw := fun x ↦
    if hx : x ∈ U then ⟨w,gen_mem V hn D U f he x hx⟩ else 0
  have hs (x) (hx : x ∈ U) : (s x).val = w := by simp only [s,dite_eq_left hx]
  have hr (x : V.scheme) (hx : x ∈ U) : (divMod V hn D).RegAt x s := by
    change (ratSheaf V.scheme).RegAt x (fun y ↦ (s y).val)
    apply (const_global V.scheme w).regAt x |>.congr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using (hs y hy).symm
  let g := fun x ↦ LinearMap.toSpanSingleton (V.scheme.𝒪 x) (divMod V hn D x) (s x)
  have hg : V.scheme.𝒪.self.HomRegOn (divMod V hn D) (U : Set V.scheme) g := by
    intro x hx a ha
    exact ha.smul (hr x hx)
  exact (V.scheme.𝒪.freeOn_self _).of_bijective hg fun x hx ↦
    local_basis V hn D U f he x hx _ (hs x hx)

theorem line (h : HasEquations V D) (x : V.scheme) : (divMod V hn D).FreeAt x Unit := by
  obtain ⟨U,hx,f,he⟩ := h x
  exact ⟨U,U.isOpen.mem_nhds hx,trivialize V hn D U f he⟩

theorem wall_fp (C : WeilDivisor V.scheme) (h : ∀ E, C E ≤ D E)
    (hd : HasEquations V D) (hc : HasEquations V C) : (wall V hn D C h).FP := by
  have hv : (divMod V hn D).VB := fun x ↦ (line V hn D hd x).vbAt
  exact ModSh.FP.coker (inc V hn D C h) (fun x ↦ (line V hn C hc x).qcAt) hv.fp

#print axioms line
#print axioms wall_fp
end Q478.Wall58
