import TestThick60RestrictionLocal
import TestTwist58Reduced
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-! # The single-prime quotient is the direct image of the restricted line bundle

The immersion can be any reduced closed model of the prime. The comparison is
compatible with the quotient map, so it detects the image of the given class,
not just nonvanishing of some cohomology group. No smoothness of the prime is used.
-/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.Twist58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section Closed
variable {X T : Scheme.{0}} (i : T ⟶ X) [IsClosedImmersion i] {M : ModSh.{0,0,0} X.𝒪}

/-- If `M/P` already lives on `T` and restriction kills `P`, the push-pull
unit has exactly kernel `P`. The first inclusion uses naturality under `mkQ`. -/
private lemma unit_ker_of_push (P : M.Sub) (h : (i.map𝒪.unitMod P.quotient).IsPush)
    (kill : ∀ (y : T) (a : M (i y)), a ∈ P (i y) → i.map𝒪.unitMod M y a = 0) :
    (i.map𝒪.unitMod M).transpose.ker = P := by
  have b := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding i)).mp h
  have c := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding i)).mp
    (i.map𝒪.isPush_counitMod (i.map𝒪.pullMod M))
  apply ModSh.Sub.ext
  funext x
  apply Submodule.ext
  intro a
  change (i.map𝒪.unitMod M).transpose x a = 0 ↔ a ∈ P x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hx
    rw [← (c.1 y).1.eq_iff, map_zero, ModSh.Map.counitMod_transpose]
    refine ⟨fun ha ↦ ?_, kill y a⟩
    suffices hq : P.mkQ (i y) a = 0 from (Submodule.Quotient.mk_eq_zero _).mp hq
    apply (b.1 y).1
    rw [← i.map𝒪.pullHom_unitMod, ha, map_zero, map_zero]
  · have hq : P.mkQ x a = 0 := (b.2 x hx).elim _ _
    exact iff_of_true ((c.2 x hx).elim _ _) ((Submodule.Quotient.mk_eq_zero _).mp hq)

private lemma unit_onto (M : ModSh.{0,0,0} X.𝒪) (x : X) :
    Surjective ((i.map𝒪.unitMod M).transpose x) := by
  have c := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding i)).mp
    (i.map𝒪.isPush_counitMod (i.map𝒪.pullMod M))
  intro b
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨a,ha⟩ := (i.map𝒪.isBC_unitMod M y).surjective (i.stalkMap_surjective y)
      (i.map𝒪.counitMod (i.map𝒪.pullMod M) y b)
    exact ⟨a, (c.1 y).1 ((ModSh.Map.counitMod_transpose (i.map𝒪.unitMod M) y a).trans ha)⟩
  · exact ⟨0, (c.2 x hx).elim _ _⟩
end Closed

variable (W : ComplexVariety) [Smooth W.structural] (hw : W.IsNormal)
    (D : WeilDivisor W.scheme) (E : PrimeDivisor W.scheme)
    {T : Scheme.{0}} (i : T ⟶ W.scheme) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (hi : Set.range i = closure ({E.1} : Set W.scheme))
include hi

local notation "L" => divMod W hw D
local notation "P" => ModSh.Hom.range (inc W hw D (D - Finsupp.single E 1) (drop_le D E))

/-- Exactness at `O(D)` for the actual reduced closed immersion. -/
theorem prime_restriction_ker : (i.map𝒪.unitMod L).transpose.ker = P := by
  apply unit_ker_of_push i
  · apply wall_push
    intro F
    by_cases e : E = F
    · subst F
      exact Or.inr ⟨by simp, hi.ge (subset_closure rfl)⟩
    · exact Or.inl (by simp [e])
  · have hle : centre E.1 ≤ i.ker := by
      rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
      apply eq_top_iff.mpr
      intro t _
      change i t ∈ ((centre E.1).support : Set W.scheme)
      rw [centre, coe_support_vanishingIdeal]
      exact hi.le (mem_range_self t)
    rintro y _ ⟨a,rfl⟩
    obtain ⟨r,hr,b,hb⟩ := prime_divisible W hw D E (i y) a
    have he : i.map𝒪 y r = 0 := i.stalk_ker_le y (stalk_mono hle _ hr)
    rw [← hb, LinearMap.map_smulₛₗ, he, zero_smul]

/-- The isomorphism over the ambient scheme, with the actual direct image as target. -/
def prime_restriction_equiv : (P).quotient.Equiv (i.map𝒪.pushMod (i.map𝒪.pullMod L)) := by
  let u := (i.map𝒪.unitMod L).transpose
  have hk : u.ker = P := prime_restriction_ker W hw D E i hi
  refine ModSh.Equiv.ofBijective ((P).liftQ u hk.ge) (fun x ↦ ⟨?_,?_⟩)
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨a,rfl⟩ := (P).mkQ_surjective x z
    change u x a = 0 → (P).mkQ x a = 0
    exact fun ha ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hk.le x ha)
  · intro b
    obtain ⟨a,ha⟩ := unit_onto i L x b
    exact ⟨(P).mkQ x a,ha⟩

theorem prime_restriction_comp :
    (prime_restriction_equiv W hw D E i hi).toHom.comp (P).mkQ = (i.map𝒪.unitMod L).transpose := by
  ext x : 2
  exact LinearMap.ext fun _ ↦ rfl

/-- The morphism over the immersion, obtained by applying the counit. -/
def prime_restriction_map : ModSh.Map i.map𝒪 (P).quotient (i.map𝒪.pullMod L) :=
  (i.map𝒪.counitMod (i.map𝒪.pullMod L)).precomp (prime_restriction_equiv W hw D E i hi).toHom

theorem prime_restriction_precomp :
    (prime_restriction_map W hw D E i hi).precomp (P).mkQ = i.map𝒪.unitMod L := by
  apply ModSh.Map.ext
  funext y
  exact LinearMap.ext (ModSh.Map.counitMod_transpose (i.map𝒪.unitMod L) y)

theorem prime_restriction_isPush : (prime_restriction_map W hw D E i hi).IsPush :=
  ((i.map𝒪.isPush_counitMod (i.map𝒪.pullMod L)).precomp_iff _).mpr fun x ↦
    (prime_restriction_equiv W hw D E i hi x).bijective

/-- Closed direct image preserves cohomology in every degree. -/
def prime_restriction_H_equiv (j : ℤ) : (P).quotient.H j ≃+ (i.map𝒪.pullMod L).H j :=
  AddEquiv.ofBijective _ ((prime_restriction_isPush W hw D E i hi).bijective_H_closed
    (IsClosedImmersion.isClosedEmbedding i) j)

theorem prime_restriction_H_mkQ (j : ℤ) (b : (L).H j) :
    prime_restriction_H_equiv W hw D E i hi j ((P).mkQ.H j b) = (i.map𝒪.unitMod L).H j b := by
  change (prime_restriction_map W hw D E i hi).H j ((P).mkQ.H j b) = _
  rw [← AddMonoidHom.comp_apply, ← ModSh.Map.precomp_H, prime_restriction_precomp]

theorem prime_restriction_nonzero_iff (j : ℤ) (b : (L).H j) :
    (i.map𝒪.unitMod L).H j b ≠ 0 ↔ (P).mkQ.H j b ≠ 0 := by
  rw [← prime_restriction_H_mkQ W hw D E i hi, ne_eq, EmbeddingLike.map_eq_zero_iff]

#print axioms prime_restriction_ker
#print axioms prime_restriction_equiv
#print axioms prime_restriction_comp
#print axioms prime_restriction_precomp
#print axioms prime_restriction_isPush
#print axioms prime_restriction_H_equiv
#print axioms prime_restriction_H_mkQ
#print axioms prime_restriction_nonzero_iff
end Q478.Power60
