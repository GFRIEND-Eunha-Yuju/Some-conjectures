import TestThick60Stalk
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-! # Ordinary quotients and actual closed base changes

For any sheaf of modules and any ideal, the quotient is the direct image of
its ordinary pullback. Its cohomology comparison intertwines the quotient
map and the pullback unit. No flatness or cohomological base change is used.
-/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {A : Type} [CommRing A] {Z Y : Scheme.{0}} (f : Z ⟶ Sp A)
    (M : ModSh.{0,0,0} Z.𝒪) (J : Ideal A)
    {i : Y ⟶ Z} {g : Y ⟶ Sp (A ⧸ J)}
    (sq : IsPullback i g f (Sp.map (Ideal.Quotient.mk J)))
include sq

lemma thick_off (x : Z) (hx : x ∉ Set.range i) : multiples f M J x = ⊤ := by
  have := thick_closed f J sq
  have hk : i.ker.stalk x = ⊤ := by
    by_contra ne
    have h := i.ker.mem_support_iff_stalk_ne_top.mpr ne
    change x ∈ (i.ker.support : Set Z) at h
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact hx h
  have h : J.map (f.spStalk x) = (⊤ : Ideal (Z.𝒪 x)) := (thick_stalk f J sq x).symm.trans hk
  rw [multiples_stalk, h, Submodule.top_smul]

/-- On the original scheme the kernel of the adjunction unit is exactly `J M`. -/
theorem thick_unit_ker : (i.map𝒪.unitMod M).transpose.ker = multiples f M J := by
  have := thick_closed f J sq
  have b := (ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding i)).mp
    (i.map𝒪.isPush_counitMod (i.map𝒪.pullMod M))
  apply ModSh.Sub.ext
  funext x
  apply Submodule.ext
  intro a
  change (i.map𝒪.unitMod M).transpose x a = 0 ↔ a ∈ multiples f M J x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hx
    rw [← (b.1 y).1.eq_iff, map_zero, ModSh.Map.counitMod_transpose]
    exact thick_unit_zero_iff f M J sq y a
  · rw [thick_off f M J sq x hx]
    exact iff_of_true ((b.2 x hx).elim _ _) Submodule.mem_top

def thick_push : (multiples f M J).quotient.Hom (i.map𝒪.pushMod (i.map𝒪.pullMod M)) :=
  (multiples f M J).liftQ (i.map𝒪.unitMod M).transpose (thick_unit_ker f M J sq).ge

theorem thick_push_comp :
    (thick_push f M J sq).comp (multiples f M J).mkQ = (i.map𝒪.unitMod M).transpose :=
  ModSh.Sub.liftQ_comp_mkQ _ _ _

/-- The comparison as a map over the closed immersion. -/
def thick_map : ModSh.Map i.map𝒪 (multiples f M J).quotient (i.map𝒪.pullMod M) :=
  (i.map𝒪.counitMod (i.map𝒪.pullMod M)).precomp (thick_push f M J sq)

lemma thick_map_mkQ (y : Y) (a : M (i y)) :
    thick_map f M J sq y ((multiples f M J).mkQ (i y) a) = i.map𝒪.unitMod M y a :=
  ModSh.Map.counitMod_transpose (i.map𝒪.unitMod M) y a

theorem thick_map_precomp :
    (thick_map f M J sq).precomp (multiples f M J).mkQ = i.map𝒪.unitMod M := by
  apply ModSh.Map.ext
  funext y
  apply LinearMap.ext
  exact thick_map_mkQ f M J sq y

theorem thick_isPush : (thick_map f M J sq).IsPush := by
  have := thick_closed f J sq
  rw [ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding i)]
  constructor
  · intro y
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a
      obtain ⟨a,rfl⟩ := (multiples f M J).mkQ_surjective _ a
      rw [thick_map_mkQ, thick_unit_zero_iff f M J sq, ModSh.Sub.mkQ_stalk,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact id
    · intro b
      obtain ⟨a,ha⟩ := (i.map𝒪.isBC_unitMod M y).surjective (i.stalkMap_surjective y) b
      exact ⟨(multiples f M J).mkQ _ a, (thick_map_mkQ f M J sq y a).trans ha⟩
  · intro x hx
    suffices h : ∀ z : (multiples f M J).quotient x, z = 0 from
      ⟨fun z w ↦ (h z).trans (h w).symm⟩
    intro z
    obtain ⟨a,rfl⟩ := (multiples f M J).mkQ_surjective _ z
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      thick_off f M J sq x hx]
    exact Submodule.mem_top

theorem thick_H_bijective (j : ℤ) : Bijective ((thick_map f M J sq).H j) := by
  have := thick_closed f J sq
  exact (thick_isPush f M J sq).bijective_H_closed (IsClosedImmersion.isClosedEmbedding i) j

/-- The cohomology of the quotient on `Z` is that of the pulled-back sheaf on `Y`. -/
def thick_H_equiv (j : ℤ) : (multiples f M J).quotient.H j ≃+ (i.map𝒪.pullMod M).H j :=
  AddEquiv.ofBijective _ (thick_H_bijective f M J sq j)

theorem thick_H_equiv_mkQ (j : ℤ) (a : M.H j) :
    thick_H_equiv f M J sq j ((multiples f M J).mkQ.H j a) = (i.map𝒪.unitMod M).H j a := by
  change (thick_map f M J sq).H j ((multiples f M J).mkQ.H j a) = _
  rw [← AddMonoidHom.comp_apply, ← ModSh.Map.precomp_H, thick_map_precomp]

theorem thick_nonzero_iff (j : ℤ) (a : M.H j) :
    (i.map𝒪.unitMod M).H j a ≠ 0 ↔ (multiples f M J).mkQ.H j a ≠ 0 := by
  rw [← thick_H_equiv_mkQ f M J sq, ne_eq, EmbeddingLike.map_eq_zero_iff]

#print axioms thick_unit_ker
#print axioms thick_push_comp
#print axioms thick_map_precomp
#print axioms thick_isPush
#print axioms thick_H_equiv
#print axioms thick_H_equiv_mkQ
#print axioms thick_nonzero_iff
end Q478.Power60
