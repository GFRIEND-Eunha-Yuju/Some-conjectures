import TestPower60FieldTracePoleRegular

/-! The canonical inclusion into O_Y(A) and the normalized trace on its
actual direct image. All stalks of the retraction have the same generic formula. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

variable {X Y : ComplexVariety} (p : Y.scheme ⟶ X.scheme)
    (hy : Y.IsNormal) (A : WeilDivisor Y.scheme) (ha : ∀ F, 0 ≤ A F)

/-- Effective Cartier inclusion, sending 1 to the constant rational function 1. -/
def onePole : (divMod Y hy A).Raw := fun y =>
  ⟨(1 : Y.scheme.functionField), (mem_all_iff Y hy A 1).mpr (Or.inr (fun F => by rw [ord_one, zero_add]; exact ha F)) y⟩

def toPole : Y.scheme.𝒪.self.Hom (divMod Y hy A) := by
  let g := fun y => LinearMap.toSpanSingleton (Y.scheme.𝒪 y) (divMod Y hy A y) (onePole hy A ha y)
  have hg : Y.scheme.𝒪.self.HomRegOn (divMod Y hy A) Set.univ g := by
    intro y _ r hr
    have h : (divMod Y hy A).RegAt y (onePole hy A ha) := (const_global Y.scheme 1).regAt y
    exact hr.smul h
  exact hg.hom

lemma toPole_val (y : Y.scheme) (a : Y.scheme.Os y) :
    (toPole hy A ha y a).val = Y.scheme.toFn y a := by
  change (show Y.scheme.presheaf.stalk y from a) • (1 : Y.scheme.functionField) = _
  rw [Algebra.smul_def, mul_one]
  rfl

/-- The map is pullback followed by the inclusion; not an abstract injection. -/
abbrev poleMap : ModSh.Map p.map𝒪 X.scheme.𝒪.self (divMod Y hy A) :=
  p.map𝒪.toMod.postcomp (toPole hy A ha)

lemma poleMap_value (r : X.scheme.Raw) :
    poleValue p hy A ((poleMap p hy A ha).transpose.rawMap r) = Y.scheme.atGen (p.rawMap r) := by
  let y := genericPoint Y.scheme
  have e := (poleMap p hy A ha).counitMod_transpose y (r (p y))
  have h := congrArg (fun z : divMod Y hy A y => z.val) e
  have he := toPole_val hy A ha y (p.rawMap r y)
  rw [Y.scheme.toFn_genericPoint] at he
  exact h.trans he

variable [IsDominant p] [IsFinite p] [Smooth X.structural] (D : WeilDivisor X.scheme)
    {m : ℕ} (hm : 0 < m) (hd : ∀ P, D P ≤ 1) (hb : PoleBound p A D m)

include hm hd hb in
private lemma pole_exists (x : X.scheme) (z : poleDirect p hy A x) :
    ∃ u : X.scheme.Os x, ∀ s : (poleDirect p hy A).Raw, (poleDirect p hy A).RegAt x s → s x = z →
      X.scheme.toFn x u = tr X.structural p (poleValue p hy A s) := by
  obtain ⟨t,ht,rfl⟩ := (poleDirect p hy A).exists_regAt z
  obtain ⟨u,hu⟩ := pole_regular p hy A D hm hd hb ht
  exact ⟨u,fun _ hs e => by rw [poleValue_eq p hy A hs ht e, hu]⟩

def poleStalk (x : X.scheme) (z : poleDirect p hy A x) : X.scheme.Os x :=
  (pole_exists p hy A D hm hd hb x z).choose

lemma poleStalk_spec {x : X.scheme} {s : (poleDirect p hy A).Raw} (hs : (poleDirect p hy A).RegAt x s) :
    X.scheme.toFn x (poleStalk p hy A D hm hd hb x (s x)) = tr X.structural p (poleValue p hy A s) :=
  (pole_exists p hy A D hm hd hb x (s x)).choose_spec s hs rfl

def poleLinear (x : X.scheme) : poleDirect p hy A x →ₗ[X.scheme.𝒪 x] X.scheme.𝒪.self x where
  toFun := poleStalk p hy A D hm hd hb x
  map_add' z w := by
    obtain ⟨s,hs,rfl⟩ := (poleDirect p hy A).exists_regAt z
    obtain ⟨t,ht,rfl⟩ := (poleDirect p hy A).exists_regAt w
    apply X.scheme.toFn_injective x
    change X.scheme.toFn x (poleStalk p hy A D hm hd hb x ((s+t) x)) = X.scheme.toFn x
      (poleStalk p hy A D hm hd hb x (s x) + poleStalk p hy A D hm hd hb x (t x))
    have hv : poleValue p hy A (s+t) = poleValue p hy A s + poleValue p hy A t := by
      let y := genericPoint Y.scheme
      exact congrArg (fun z : divMod Y hy A y => z.val)
        (map_add (p.map𝒪.counitMod (divMod Y hy A) y) (s (p y)) (t (p y)))
    rw [map_add, poleStalk_spec p hy A D hm hd hb (hs.add ht), poleStalk_spec p hy A D hm hd hb hs,
      poleStalk_spec p hy A D hm hd hb ht, hv, tr_add]
  map_smul' a z := by
    obtain ⟨r,hr,rfl⟩ := X.scheme.exists_regAt (x := x) a
    obtain ⟨s,hs,rfl⟩ := (poleDirect p hy A).exists_regAt z
    apply X.scheme.toFn_injective x
    change X.scheme.toFn x (poleStalk p hy A D hm hd hb x ((r • s) x)) =
      X.scheme.toFn x (r x * poleStalk p hy A D hm hd hb x (s x))
    rw [map_mul, poleStalk_spec p hy A D hm hd hb (hr.smul hs), poleStalk_spec p hy A D hm hd hb hs,
      poleValue_smul p hy A hr, tr_mul]

lemma poleLinear_reg : (poleDirect p hy A).HomRegOn X.scheme.𝒪.self Set.univ
    (poleLinear p hy A D hm hd hb) := by
  intro x _ s hs
  obtain ⟨r,hr,he⟩ := X.scheme.exists_regAt (poleStalk p hy A D hm hd hb x (s x))
  apply hr.to𝒪.congr
  filter_upwards [hr.eventually, hs.eventually] with y hy' ht
  apply X.scheme.toFn_injective y
  change X.scheme.toFn y (r y) = X.scheme.toFn y (poleStalk p hy A D hm hd hb y (s y))
  rw [hy'.toFn, ← hr.toFn, he, poleStalk_spec p hy A D hm hd hb hs, poleStalk_spec p hy A D hm hd hb ht]

/-- Normalized trace on p_* O_Y(A). -/
def poleTrace : (poleDirect p hy A).Hom X.scheme.𝒪.self := (poleLinear_reg p hy A D hm hd hb).hom

lemma poleTrace_spec {x : X.scheme} {s : (poleDirect p hy A).Raw} (hs : (poleDirect p hy A).RegAt x s) :
    X.scheme.toFn x (poleTrace p hy A D hm hd hb x (s x)) = tr X.structural p (poleValue p hy A s) :=
  poleStalk_spec p hy A D hm hd hb hs

theorem poleTrace_comp : (poleTrace p hy A D hm hd hb).comp (poleMap p hy A ha).transpose =
    ModSh.Hom.id X.scheme.𝒪.self := by
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro z
  obtain ⟨r,hr,rfl⟩ := X.scheme.exists_regAt (x := x) z
  have hs := (poleMap p hy A ha).transpose.regAt hr.to𝒪
  apply X.scheme.toFn_injective x
  change X.scheme.toFn x (poleTrace p hy A D hm hd hb x
    ((poleMap p hy A ha).transpose.rawMap r x)) = X.scheme.toFn x (r x)
  rw [poleTrace_spec p hy A D hm hd hb hs, poleMap_value, p.atGen_rawMap, tr_base, hr.toFn]

#print axioms toPole_val
#print axioms poleMap_value
#print axioms poleTrace_spec
#print axioms poleTrace_comp
end Q478.Power60.FieldTrace
