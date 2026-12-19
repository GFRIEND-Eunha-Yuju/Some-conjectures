import TestTwist58Support
import TestWall58Frame
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! Pass from order inequalities to *scheme-theoretic* support. A local
section vanishing on the closed subscheme raises the order at each changed
prime through the relevant open. Unlike annihilation by global sections,
this works for every stalk and for the reduced difference itself. -/
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase Q478.Wall58

private lemma nearby (j : Z ⟶ X) [IsClosedImmersion j] (z : Z) (U : X.Opens)
    (hz : j z ∈ U) (s : Γ(X,U)) (h : j.map𝒪 z (X.germOs U (j z) hz s) = 0) :
    ∀ᶠ y in 𝓝 (j z), ∀ t : Z, j t = y → ∀ ht : j t ∈ U,
      j.stalkMap t (X.presheaf.germ U (j t) ht s) = 0 := by
  rw [← Filter.eventually_comap, ← j.isClosedEmbedding.isInducing.nhds_eq_comap]
  change j.stalkMap z (X.presheaf.germ U (j z) hz s) = 0 at h
  rw [j.germ_stalkMap_apply] at h
  obtain ⟨V,hV,a,b,hab⟩ := Z.presheaf.germ_eq z (U := j ⁻¹ᵁ U) (V := j ⁻¹ᵁ U)
    hz hz (j.app U s) 0 (by rw [map_zero]; exact h)
  filter_upwards [V.isOpen.mem_nhds hV] with t ht
  intro _
  rw [j.germ_stalkMap_apply, ← Z.presheaf.germ_res_apply a t ht, hab, map_zero,map_zero]

variable (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)
    (h : ∀ E, C E ≤ D E) (j : Z ⟶ V.scheme) [IsClosedImmersion j]
    (step : ∀ E : PrimeDivisor V.scheme, D E = C E ∨ (D E = C E + 1 ∧ E.1 ∈ range j))

include step in
lemma wall_kernel (z : Z) (r : V.scheme.𝒪 (j z)) (hr : j.map𝒪 z r = 0)
    (m : wall V hn D C h (j z)) : r • m = 0 := by
  obtain ⟨U,hz,s,rfl⟩ := V.scheme.presheaf.exists_germ_eq r
  have : Nonempty U := ⟨⟨_,hz⟩⟩
  obtain ⟨g,rfl⟩ := (exact_wall V hn D C h).surj (j z) m
  rw [← map_smul]
  apply ((exact_wall V hn D C h).exact (j z) _).mpr
  let f : V.scheme.functionField := g.val
  have hf : f ∈ divSub V hn D (j z) := g.property
  suffices V.scheme.presheaf.germ U (j z) hz s • f ∈ divSub V hn C (j z) from ⟨⟨_,this⟩,rfl⟩
  rw [Algebra.smul_def, V.scheme.algebraMap_germ_eq_germToFunctionField hz s]
  by_cases hs : s = 0
  · simp [hs]
  by_cases hf0 : f = 0
  · simp [hf0]
  have hne := (map_ne_zero_iff _ (V.scheme.germToFunctionField_injective _)).mpr hs
  rw [mem_stalk_iff] at hf ⊢
  filter_upwards [hf,U.isOpen.mem_nhds hz,nearby j z U hz s hr] with y hy hyU hyj
  right
  intro E he
  have hm := hy.resolve_left hf0 E he
  have hu : E.1 ∈ U := he.symm ▸ hyU
  have ho := ord_nonneg_of_section V.scheme U s hs E.1 hu
  rw [V.scheme.ord_mul hne hf0]
  rcases step E with e|⟨e,t,ht⟩
  · omega
  have : IsIntegrallyClosed (V.scheme.presheaf.stalk E.1) := hn _
  have hpos : V.scheme.ord (V.scheme.germToFunctionField U s) E.1 ≠ 0 := by
    intro hz'
    obtain ⟨a,ha,heq⟩ := exists_stalk_unit_of_ord_eq_zero V.scheme E.1 E.2 _ hne hz'
    have hu' : IsUnit (V.scheme.presheaf.germ U E.1 hu s) := by
      rwa [← (IsFractionRing.injective (V.scheme.presheaf.stalk E.1) V.scheme.functionField)
        (heq.trans (V.scheme.algebraMap_germ_eq_germToFunctionField hu s).symm)]
    have hu'' : ∀ h' : j t ∈ U, IsUnit (V.scheme.presheaf.germ U (j t) h' s) := by
      rw [ht]; exact fun _ => hu'
    exact (IsUnit.map (j.stalkMap t).hom (hu'' (ht.symm ▸ hu))).ne_zero
      (hyj t (ht.trans he) (ht.symm ▸ hu))
  omega

include step in
lemma wall_push : (j.map𝒪.unitMod (wall V hn D C h)).IsPush := by
  refine push_of_annihilation _ _ ?_ (wall_kernel V hn D C h j step)
  intro x hx
  let U : V.scheme.Opens := ⟨_,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have e := wall_zero V hn D C h U (fun E he => (step E).resolve_right (fun a => he a.2)) x hx
  exact ⟨fun a b => (e a).trans (e b).symm⟩

#print axioms wall_kernel
#print axioms wall_push
end Q478.Twist58
