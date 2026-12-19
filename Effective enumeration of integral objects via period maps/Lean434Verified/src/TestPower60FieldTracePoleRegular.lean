import TestPower60FieldTracePoleChart

/-! Local regularity of normalized trace on the genuine direct image of the
order sheaf. The bound below uses OAI's Q-Cartier pullback, computed with
index one on a smooth variety. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 Q478.Discrepancy56 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

attribute [local instance] fieldModule

variable {X Y : ComplexVariety} (p : Y.scheme ⟶ X.scheme) [IsDominant p]
    (hy : Y.IsNormal) (A : WeilDivisor Y.scheme)

abbrev poleDirect := p.map𝒪.pushMod (divMod Y hy A)

def poleValue (s : (poleDirect p hy A).Raw) : Y.scheme.Fn :=
  ((p.map𝒪.counitMod (divMod Y hy A)).rawMap s (genericPoint Y.scheme)).val

lemma gen_over {x : X.scheme} {U : X.scheme.Opens} (hx : x ∈ U) :
    p (genericPoint Y.scheme) ∈ U := by
  rw [p.genericPoint_map]
  exact ((genericPoint_spec X.scheme).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

lemma poleValue_eq {x : X.scheme} {s t : (poleDirect p hy A).Raw}
    (hs : (poleDirect p hy A).RegAt x s) (ht : (poleDirect p hy A).RegAt x t)
    (he : s x = t x) : poleValue p hy A s = poleValue p hy A t := by
  obtain ⟨U,hx,hU⟩ := TopSite.exists_open_forall (hs.eventuallyEq ht he)
  exact congrArg (fun z => ((p.map𝒪.counitMod (divMod Y hy A)) (genericPoint Y.scheme) z).val)
    (hU _ (gen_over p hx))

lemma poleValue_smul {x : X.scheme} {r : X.scheme.Raw} (hr : X.scheme.RegAt x r)
    (s : (poleDirect p hy A).Raw) : poleValue p hy A (r • s) =
      p.mapFn (X.scheme.toFn x (r x)) * poleValue p hy A s := by
  rw [hr.toFn, ← p.atGen_rawMap]
  let y := genericPoint Y.scheme
  let c := p.map𝒪.counitMod (divMod Y hy A)
  have e := LinearMap.map_smulₛₗ (c y) (r (p y)) (s (p y))
  have h := congrArg (fun z : divMod Y hy A y => z.val) e
  change poleValue p hy A (r • s) = Y.scheme.toFn y (p.rawMap r y) * poleValue p hy A s at h
  rw [Y.scheme.toFn_genericPoint] at h
  exact h

omit [IsDominant p] in
/-- The germ of a regular direct-image section has the claimed order bound
at every height-one point of the preimage, with its *same* generic value. -/
lemma poleValue_bound {W : X.scheme.Opens} {s : (poleDirect p hy A).Raw}
    (hs : (poleDirect p hy A).RegOn W s) (F : PrimeDivisor Y.scheme) (hf : p F.1 ∈ W) :
    boundedAt Y A F.1 (poleValue p hy A s) := by
  let v := (p.map𝒪.counitMod (divMod Y hy A)).rawMap s
  have h : (ratSheaf Y.scheme).RegAt F.1 (fun y => (v y).val) :=
    (p.map𝒪.counitMod (divMod Y hy A)).regAt (hs hf)
  have he : ∀ᶠ y in 𝓝 F.1, (show Y.scheme.functionField from (v y).val) = (v F.1).val :=
    (fieldGerms Y.scheme).regAt_modSh.mp h
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp he
  have e : (show Y.scheme.functionField from poleValue p hy A s) = (v F.1).val :=
    hu (((genericPoint_spec Y.scheme).specializes (Set.mem_univ F.1)).mem_open ho hx)
  apply (congrArg (boundedAt Y A F.1) e).mpr
  exact ModSh.Sub.core_le (M := ratSheaf Y.scheme) (bound Y hy A) F.1 (v F.1).property

variable [Smooth X.structural] (D : WeilDivisor X.scheme)

lemma smoothQ : IsQCartier X.scheme (rationalize X.scheme D) := by
  refine ⟨1, by decide, fun x => ?_⟩
  obtain ⟨U,hx,d,hd⟩ := smooth_equation X D x
  refine ⟨U,hx,d,fun P hP => ?_⟩
  rw [hd P hP, Nat.cast_one, one_mul]
  rfl

/-- Actual coefficient of p*D; there is no assumption on its multiplicity. -/
abbrev polePull := pullbackQCartier (normal_of_smooth X.structural) p
  (rationalize X.scheme D) (smoothQ D)

lemma polePull_eq (U : X.scheme.Opens) (d : X.scheme.functionFieldˣ)
    (hd : ∀ P : PrimeDivisor X.scheme, P.1 ∈ U → X.scheme.ord d.val P.1 = D P)
    (F : PrimeDivisor Y.scheme) (hf : p F.1 ∈ U) :
    polePull p D F = (Y.scheme.ord (functionFieldPullback p d.val) F.1 : ℚ) := by
  rw [polePull, pullbackQCartier_apply_of_local _ p _ _ 1 (by decide) U d _ F hf,
    Nat.cast_one, div_one]
  intro P hp
  rw [hd P hp, Nat.cast_one, one_mul]
  rfl

/-- The coefficient-wise inequality m A ≤ (m-1) p*D. -/
def PoleBound (m : ℕ) : Prop := ∀ F : PrimeDivisor Y.scheme,
  (m : ℚ) * (A F : ℚ) ≤ ((m-1 : ℕ) : ℚ) * polePull p D F

variable [IsFinite p] {m : ℕ}

theorem pole_regular (hm : 0 < m) (hd : ∀ P, D P ≤ 1) (hb : PoleBound p A D m)
    {x : X.scheme} {s : (poleDirect p hy A).Raw} (hs : (poleDirect p hy A).RegAt x s) :
    ∃ u : X.scheme.Os x, X.scheme.toFn x u = tr X.structural p (poleValue p hy A s) := by
  obtain ⟨W,hx,hw⟩ := hs.exists_regOn
  obtain ⟨V,hv,d,he⟩ := smooth_equation X D x
  obtain ⟨U,hu,hxu,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ V from ⟨hx,hv⟩)
  let : Nonempty U := ⟨⟨x,hxu⟩⟩
  let : Nonempty (p ⁻¹ᵁ U) := ⟨⟨genericPoint Y.scheme, gen_over p hxu⟩⟩
  let t : Y.scheme.functionField := poleValue p hy A s
  by_cases ht : t = 0
  · refine ⟨0, ?_⟩
    change X.scheme.toFn x 0 = tr X.structural p t
    rw [ht, ← map_zero p.mapFn, tr_base, map_zero]
  apply tr_of_section p hxu t
  apply fieldTrace_regular p (normal_of_smooth X.structural) hy U hu hm d
  · intro P hp
    rw [he P (hle hp).2]
    exact hd P
  intro F hf
  have h₁ : 0 ≤ Y.scheme.ord t F.1 + A F :=
    (poleValue_bound p hy A hw F (hle hf).1).resolve_left ht F rfl
  have h₂ := hb F
  rw [polePull_eq p D V d he F (hle hf).2] at h₂
  have h₃ : (m : ℤ) * A F ≤ ((m-1 : ℕ) : ℤ) *
      Y.scheme.ord (functionFieldPullback p d.val) F.1 := by exact_mod_cast h₂
  have h₄ := mul_nonneg (Int.natCast_nonneg m) h₁
  rw [mul_add] at h₄
  omega

#print axioms poleValue_eq
#print axioms poleValue_smul
#print axioms poleValue_bound
#print axioms polePull_eq
#print axioms pole_regular
end Q478.Power60.FieldTrace
