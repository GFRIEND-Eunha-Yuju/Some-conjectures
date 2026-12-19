import TestThick60Double
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Closed intersections, functorial detection and dimension

We use the sum of the ideals, not a reduced model of the set-theoretic
intersection. Classes in this file are always images of the same class. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X Y Z : Scheme.{0}} {ι : Type} {B : ι → X.IdealSheafData}
    {N : ModSh.{0,0,0} X.𝒪} {q : ℤ} {c : N.H q}

/-- The canonical closed intersection indexed by `s`. -/
abbrev multiIdeal (B : ι → X.IdealSheafData) (s : Set ι) : X.IdealSheafData :=
  ⨆ k : s, B k.val

abbrev multiInclusion (B : ι → X.IdealSheafData) (s : Set ι) := (multiIdeal B s).subschemeι

/-- Nonvanishing on a smaller scheme implies nonvanishing on the containing
closed subscheme, via the actual restriction of `c`. -/
theorem unit_nonzero_of_ker_le (i : Y ⟶ X) [IsClosedImmersion i] (u : Z ⟶ X)
    (hle : i.ker ≤ u.ker) (hu : (u.map𝒪.unitMod N).H q c ≠ 0) :
    (i.map𝒪.unitMod N).H q c ≠ 0 := by
  let v := IsClosedImmersion.lift i u hle
  have h : ((v ≫ i).map𝒪.unitMod N).H q c ≠ 0 := by
    rw [show v ≫ i = u from IsClosedImmersion.lift_fac i u hle]
    exact hu
  intro hz
  exact (unit_comp_nonzero_iff i v N q c).mp h (by rw [hz,map_zero])

/-- The iteration of closed immersions really has the sum ideal. -/
theorem ker_intersection (i : Y ⟶ X) [IsClosedImmersion i] (j : Z ⟶ Y)
    (I : X.IdealSheafData) (hj : j.ker = I.comap i) : (j ≫ i).ker = I ⊔ i.ker := by
  let K := I ⊔ i.ker
  have le : i.ker ≤ K.subschemeι.ker := by rw [ker_subschemeι]; exact le_sup_right
  let v := IsClosedImmersion.lift i K.subschemeι le
  have hv : v ≫ i = K.subschemeι := IsClosedImmersion.lift_fac i _ le
  apply le_antisymm
  · rw [Scheme.Hom.ker_comp]
    have hle : j.ker ≤ v.ker := by
      rw [hj, ← le_map_iff_comap_le, ← Scheme.Hom.ker_comp, hv, ker_subschemeι]
      exact le_sup_left
    have h : v.ker.map i = K := by rw [← Scheme.Hom.ker_comp,hv,ker_subschemeι]
    exact (map_mono i hle).trans_eq h
  · refine sup_le ?_ (Scheme.Hom.le_ker_comp j i)
    rw [Scheme.Hom.ker_comp,le_map_iff_comap_le,hj]

theorem ker_insert_label (s : Set ι) (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal B s) (l : ι) (j : Z ⟶ Y) (hj : j.ker = (B l).comap i) :
    (j ≫ i).ker = multiIdeal B (insert l s) := by
  rw [ker_intersection i j (B l) hj,hi]
  simp only [multiIdeal,iSup_subtype,iSup_insert]

/-- Empty schemes cannot detect a nonzero class, with no finiteness needed. -/
theorem nonempty_of_H_ne_zero {M : ModSh.{0,0,0} Y.𝒪} {a : M.H q} (ha : a ≠ 0) :
    Nonempty Y := by
  by_contra! h
  have e : ModSh.Hom.id M = 0 := by
    ext x : 2
    exact isEmptyElim (show Y from x)
  have he := congrArg (fun f : M.Hom M ↦ f.H q) e
  rw [ModSh.Hom.id_H,ModSh.Hom.zero_H] at he
  exact ha (DFunLike.congr_fun he a)

/-- Dimension on the entire stratum, which need not be connected. -/
theorem snc_intersection_dim {π : X ⟶ Sp ℂ} [PreconnectedSpace X]
    (snc : π.SNC B) (s : Set ι) (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal B s) (hne : Nonempty Y) :
    topologicalKrullDim Y + (Nat.card s : WithBot ℕ∞) = topologicalKrullDim X := by
  have := snc.smooth
  have := (snc.stratum s hi).smooth
  obtain ⟨y⟩ := hne
  have e (z : Y) : (i ≫ π).rdim z = (i ≫ π).rdim y := by
    have h : (π.rdim (i z) : WithBot ℕ∞) = (π.rdim (i y) : WithBot ℕ∞) := by
      rw [π.rdim_eq_dim,π.rdim_eq_dim]
    have h' : π.rdim (i z) = π.rdim (i y) := Nat.cast_injective h
    rw [snc.rdim_stratum s hi z,snc.rdim_stratum s hi y] at h'
    exact Nat.add_right_cancel h'
  have : Nonempty Y := ⟨y⟩
  rw [(i ≫ π).dim_eq_iSup_rdim, ← π.rdim_eq_dim (i y), snc.rdim_stratum s hi y, Nat.cast_add]
  congr 1
  exact (iSup_congr fun z ↦ congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) (e z)).trans iSup_const

#print axioms unit_nonzero_of_ker_le
#print axioms ker_intersection
#print axioms ker_insert_label
#print axioms nonempty_of_H_ne_zero
#print axioms snc_intersection_dim
end Q478.Power60
