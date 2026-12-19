import TestFraction60Wall
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open Filter Topology
attribute [local instance] fieldModule

/-! A pointwise choice of local equations, with the transition law recorded
in the actual OAI line bundle. This avoids identifying a divisor with an
arbitrary isomorphic line without tracking its rational frame. -/
variable {V : ComplexVariety} {D C : WeilDivisor V.scheme}

abbrev Frames (V : ComplexVariety) := V.scheme → V.scheme.functionFieldˣ

def Charts (V : ComplexVariety) (D : WeilDivisor V.scheme) (f : Frames V) : Prop :=
  ∀ x : V.scheme, ∃ U : V.scheme.Opens, x ∈ U ∧ ∀ E : PrimeDivisor V.scheme, E.1 ∈ U →
    V.scheme.ord (f x).val E.1 = D E

def value (f : Frames V) (s : V.scheme.Raw) (x : V.scheme) : V.scheme.functionField :=
  algebraMap (V.scheme.presheaf.stalk x) V.scheme.functionField (s x) * (f x).val⁻¹

structure Models (V : ComplexVariety) (D : WeilDivisor V.scheme)
    (f : Frames V) (H : V.scheme.Line) : Prop where
  charts : Charts V D f
  regular : ∀ (x : V.scheme) (s : V.scheme.Raw), H.RegAt x s ↔ ∀ᶠ y in 𝓝 x, value f s y = value f s x

theorem charts_of_equations (hd : HasEquations V D) : ∃ f, Charts V D f := by
  choose U hx f hf using hd
  exact ⟨f,fun x ↦ ⟨U x,hx x,hf x⟩⟩

variable {f g : Frames V} {H J : V.scheme.Line}

theorem Charts.basis (hf : Charts V D f) (hn : V.IsNormal) :
    ∃ e : ∀ x : V.scheme, V.scheme.𝒪 x ≃ₗ[V.scheme.𝒪 x] divMod V hn D x,
      ∀ (x : V.scheme) (a : V.scheme.𝒪 x), (e x a).val =
        algebraMap (V.scheme.presheaf.stalk x) V.scheme.functionField a * (f x).val⁻¹ := by
  have h (x : V.scheme) : ∃ e : V.scheme.𝒪 x ≃ₗ[V.scheme.𝒪 x] divMod V hn D x,
      ∀ a : V.scheme.𝒪 x, (e a).val =
        algebraMap (V.scheme.presheaf.stalk x) V.scheme.functionField a * (f x).val⁻¹ := by
    obtain ⟨U,hx,eq⟩ := hf x
    let v : divMod V hn D x := ⟨_,gen_mem V hn D U (f x) eq x hx⟩
    exact ⟨LinearEquiv.ofBijective _ (local_basis V hn D U (f x) eq x hx v rfl),fun a ↦ rfl⟩
  choose e he using h
  exact ⟨e,he⟩

theorem Charts.model (hf : Charts V D f) (hn : V.IsNormal) : ∃ H, Models V D f H := by
  obtain ⟨e,he⟩ := hf.basis hn
  have hd : HasEquations V D := by
    intro x
    obtain ⟨U,hx,h⟩ := hf x
    exact ⟨U,hx,f x,h⟩
  obtain ⟨H,hH⟩ := ModSh.exists_lineBundle_regAt e (line V hn D hd)
  refine ⟨H,hf,fun x s ↦ ?_⟩
  rw [hH]
  change (ratSheaf V.scheme).RegAt x (fun y ↦ (e y (s y)).val) ↔ _
  rw [(fieldGerms V.scheme).regAt_modSh]
  change (∀ᶠ y in 𝓝 x, (e y (s y)).val = (e x (s x)).val) ↔ _
  simp only [he,value]

theorem Models.equiv (h : Models V D f H) (hn : V.IsNormal) :
    Nonempty (H.toMod.Equiv (divMod V hn D)) := by
  obtain ⟨e,he⟩ := h.charts.basis hn
  refine ⟨{ stalk := e, good := Sheets.map_of_regAt ?_ }⟩
  intro x s hs
  change (ratSheaf V.scheme).RegAt x (fun y ↦ (e y (s y)).val)
  apply (fieldGerms V.scheme).regAt_modSh.mpr
  change ∀ᶠ y in 𝓝 x, (e y (s y)).val = (e x (s x)).val
  simp only [he]
  exact (h.regular x s).mp hs

/-- The coefficient at a point is a local unit whenever the given rational
section is a local generator. -/
theorem Models.section_of_ord (h : Models V D f H) (hn : V.IsNormal)
    (v : V.scheme.functionFieldˣ) (hv : ∀ E : PrimeDivisor V.scheme, 0 ≤ V.scheme.ord v.val E.1 + D E) :
    ∃ s : V.scheme.Raw, H.Reg s ∧ (∀ z, value f s z = v.val) ∧
      ∀ (U : V.scheme.Opens), (∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord v.val E.1 + D E = 0) →
        ∀ x ∈ U, IsUnit (s x) := by
  obtain ⟨e,he⟩ := h.charts.basis hn
  have mem := (mem_all_iff V hn D v.val).mpr (Or.inr hv)
  let w : (divMod V hn D).Raw := fun y ↦ ⟨v.val,mem y⟩
  let s : V.scheme.Raw := fun y ↦ (e y).symm (w y)
  have ev (y) : e y (s y) = w y := (e y).apply_symm_apply (w y)
  have val (y) : value f s y = v.val := (he y (s y)).symm.trans (congrArg Subtype.val (ev y))
  refine ⟨s,fun x ↦ (h.regular x s).mpr (Eventually.of_forall fun y ↦ (val y).trans (val x).symm),val,?_⟩
  intro U eq x hx
  have hh (E : PrimeDivisor V.scheme) (hE : E.1 ∈ U) : V.scheme.ord (v⁻¹).val E.1 = D E := by
    rw [Units.val_inv_eq_inv_val,ord_inv _ _ v.ne_zero]
    exact neg_eq_iff_add_eq_zero.mpr (eq E hE)
  obtain ⟨b,hb⟩ := (local_basis V hn D U v⁻¹ hh x hx (w x)
    (by rw [Units.val_inv_eq_inv_val,inv_inv])).2 (e x 1)
  change b • w x = e x 1 at hb
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨b,(e x).injective ?_⟩
  change e x (b • (show V.scheme.𝒪 x from s x)) = e x 1
  rw [map_smul]
  exact (congrArg (b • ·) (ev x)).trans hb

theorem Models.generated (h : Models V D f H) (hn : V.IsNormal) (hd : FreeDiv V D) :
    H.GloballyGenerated := by
  intro x
  obtain ⟨U,hx,v,hv,eq⟩ := hd x
  obtain ⟨s,hs,_,unit⟩ := h.section_of_ord hn v hv
  exact ⟨s,hs,unit U eq x hx⟩

#print axioms Charts.model
#print axioms Models.equiv
#print axioms Models.section_of_ord
#print axioms Models.generated
end Q478.Fraction60
