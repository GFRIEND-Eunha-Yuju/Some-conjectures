import TestThick60MultiMax

/-! # Maximal detection: the original SNC family and actual divisorial maps

The labels eligible for maximisation need not exhaust the boundary. After
cutting them, we retain the complement in the original indexing type. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.Twist58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X Y : Scheme.{0}} {ι κ : Type} {π : X ⟶ Sp ℂ}
    {B : ι → X.IdealSheafData} {e : κ → ι}

/-- Even the labels outside the chosen subfamily are retained. -/
theorem multi_snc_rest (snc : π.SNC B) (he : Injective e) (s : Set κ)
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i.ker = multiIdeal (B ∘ e) s) :
    (i ≫ π).SNC (fun m : ↥((e '' s)ᶜ) ↦ (B m.val).comap i) :=
  snc.stratum_range (e := fun k : s ↦ e k.val) (m := fun m : ↥((e '' s)ᶜ) ↦ m.val)
    (he.comp Subtype.val_injective) Subtype.val_injective (fun a b eq ↦ b.2 ⟨a.val,a.2,eq⟩) hi

/-- The model used in the first-prime restriction has precisely the prime ideal. -/
theorem prime_embed_ker (R : WeilDivisor X) (F : PrimeDivisor X) :
    (embed R (R - Finsupp.single F 1)).ker = centre F.1 := by
  have : AlgebraicGeometry.IsReduced (centre F.1).subscheme := by unfold centre; infer_instance
  apply ker_eq_label
  rw [prime_range,centre,coe_support_vanishingIdeal]
  rfl

/-- Input on one prime. The maximum is taken among the sets containing it,
not just those in a particular chain. -/
theorem max_from_prime (snc : π.SNC B) (k : ι) (R : WeilDivisor X) (F : PrimeDivisor X)
    (hk : centre F.1 = B k) {N : ModSh.{0,0,0} X.𝒪} (q : ℤ) (c : N.H q)
    (hc : ((embed R (R - Finsupp.single F 1)).map𝒪.unitMod N).H q c ≠ 0) :
    ∃ s, MaxRestriction B N q c {k} s := by
  refine max_restriction snc {k} _ ?_ q c hc
  rw [prime_embed_ker,hk]
  simp only [multiIdeal,iSup_subtype,iSup_singleton,le_refl]

/-- At any model of the maximal intersection, the *actual* fibre product
with any remaining prime kills the given restriction. Lift along `inc` on
that same model without changing the target class or the degree. -/
theorem MaxRestriction.prime_step {W : ComplexVariety} {D : ι → W.scheme.IdealSheafData}
    {hw : W.IsNormal} {R : WeilDivisor W.scheme} {q : ℤ} {c : (divMod W hw R).H q}
    {seed s : Set ι} (h : MaxRestriction D (divMod W hw R) q c seed s)
    (snc : W.structural.SNC D) (i : Y ⟶ W.scheme) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal D s) (l : ι) (hl : l ∉ s) (F : PrimeDivisor W.scheme)
    (hf : centre F.1 = D l) :
    let j := pullback.fst i (centre F.1).subschemeι
    let a := (i.map𝒪.unitMod (divMod W hw R)).H q c
    (j ≫ i).ker = multiIdeal D (insert l s) ∧
    (j.map𝒪.unitMod (i.map𝒪.pullMod (divMod W hw R))).H q a = 0 ∧
    ∃ b : (i.map𝒪.pullMod (divMod W hw (R - Finsupp.single F 1))).H q, b ≠ 0 ∧
      (i.map𝒪.pullHom (inc W hw R (R - Finsupp.single F 1) (drop_le R F))).H q b = a := by
  have := snc.smooth
  have := snc.finite
  have hj := double_ker W F i
  have hu := prime_labelMap W hw R F
  rw [hf] at hu
  have hj' := hj.trans (congrArg (fun J : W.scheme.IdealSheafData ↦ J.comap i) hf)
  exact ⟨ker_insert_label s i hi l _ hj', h.zero_next i hi l hl _ hj',
    h.lift_one snc i hi l hl hu⟩

#print axioms multi_snc_rest
#print axioms prime_embed_ker
#print axioms max_from_prime
#print axioms MaxRestriction.prime_step
end Q478.Power60
