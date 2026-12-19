import TestHartogs49Coords
import TestDense49
import TestDisjoint49

/-! # Scalar coordinates on a dense open, without a common projective chart

Scalar coordinates glue on a disjoint union. On any principal open inside that
union we can then clear denominators with one common power. Neither operation
needs an irreducible source or a choice of a global chart index.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
set_option autoImplicit false

namespace Positive.TheoremSix.Hartogs49Reduced

variable {X : Scheme.{0}} {σ : Type} {ι : Type*}

/-- A regular scalar on an open is the restriction of an ambient raw function,
regular on that open only. No extension of regular functions is used here. -/
private theorem lift_scalar (V : X.Opens) (t : V.toScheme.Raw)
    (ht : ∀ y, V.toScheme.RegAt y t) :
    ∃ r : X.Raw, X.RegOn V r ∧ V.ι.rawMap r = t := by
  obtain ⟨r, e⟩ := V.ι.rawMap_surjective t
  refine ⟨r, ?_, e⟩
  intro x hx
  apply (V.ι.regAt_rawMap_iff ⟨x, hx⟩ r).mp
  rw [e]
  exact ht _

/-- Glue independent scalar coordinates. The local scaling units need not agree
across different pieces, since their intersections are empty. -/
theorem glue_coords {U : X.Opens} (j : U.toScheme ⟶ PSpace σ)
    (V : ι → X.Opens) (hVU : ∀ i, V i ≤ U)
    (hdis : Pairwise fun i l ↦ Disjoint (V i) (V l))
    (hloc : ∀ i, ∃ t : σ → (V i).toScheme.Raw,
      (∀ k y, (V i).toScheme.RegAt y (t k)) ∧ PSpace.HasCoords (X.homOfLE (hVU i) ≫ j) t) :
    ∃ t : σ → (iSup V).toScheme.Raw, (∀ k y, (iSup V).toScheme.RegAt y (t k)) ∧
      PSpace.HasCoords (X.homOfLE (iSup_le hVU) ≫ j) t := by
  classical
  choose t ht hc using hloc
  choose w hw ew using fun i k ↦ lift_scalar (V i) (t i k) (ht i k)
  let A := iSup V
  let r : σ → X.Raw := fun k x ↦ if h : ∃ i, x ∈ V i then w h.choose k x else 0
  have er (i : ι) (k : σ) (x : X) (hx : x ∈ V i) : w i k x = r k x := by
    have h : ∃ l, x ∈ V l := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (TopologicalSpace.Opens.coe_disjoint.mpr (hdis hn))
        h.choose_spec hx
    dsimp only [r]
    rw [dite_eq_left h, he]
  have res (i : ι) (k : σ) : (X.homOfLE (le_iSup V i)).rawMap (A.ι.rawMap (r k)) = t i k := by
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, Scheme.homOfLE_ι, ← ew i k]
    funext y
    exact congrArg ((V i).ι.mapOs y) (er i k ((V i).ι y) y.2).symm
  refine ⟨fun k ↦ A.ι.rawMap (r k), ?_, ?_⟩
  · intro k y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp y.2
    apply (A.ι.regAt_rawMap_iff y (r k)).mpr
    apply (hw i k _ hi).congr
    filter_upwards [(V i).isOpen.mem_nhds hi] with z hz using er i k z hz
  · apply PSpace.HasCoords.of_local
    intro y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp y.2
    refine ⟨(V i).toScheme, X.homOfLE (le_iSup V i), inferInstance,
      ⟨⟨y.1, hi⟩, ?_⟩, ?_⟩
    · exact Subtype.ext (Scheme.homOfLE_apply _ _)
    · simp only [Scheme.homOfLE_homOfLE_assoc, res]
      exact hc i

variable [Finite σ]

/-- Clear an arbitrary scalar presentation on D(d), not necessarily one coming
from a single chart. The exponent works for the entire finite family. -/
theorem clear_principal [IsAffine X] {d : X.Raw} (hd : (1 : X.Line).Reg d)
    (f : (X.unitOpen d).toScheme ⟶ PSpace σ) (t : σ → (X.unitOpen d).toScheme.Raw)
    (ht : ∀ k y, (X.unitOpen d).toScheme.RegAt y (t k)) (hc : PSpace.HasCoords f t) :
    ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
      PSpace.HasCoords f (fun k ↦ (X.unitOpen d).ι.rawMap (s k)) := by
  let W := X.unitOpen d
  choose w hw ew using fun k ↦ lift_scalar W (t k) (ht k)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun k ↦ hd.eventually_extend_func (hw k)).exists
  simp only [one_pow] at hn
  choose s hs es _ using hn
  refine ⟨s, fun k x ↦ (hs k x).scheme, ?_⟩
  have ud : IsUnit (W.ι.rawMap d) := Pi.isUnit_iff.mpr fun y ↦
    (hd.mem_unitOpen.mp y.2).map (W.ι.mapOs y)
  apply hc.scale_of (ud.pow n).unit
  intro k
  change (W.ι.rawMap d)^n * t k = W.ι.rawMap (s k)
  rw [← ew k, ← map_pow, ← map_mul]
  funext y
  rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, es k (W.ι y) y.2,
    Pi.mul_apply, Pi.pow_apply]

/-- Restrict the glued presentation to any prescribed principal open, then
return the global coordinates together with their full stalkwise ideal. -/
theorem coords_on_basicOpen [IsAffine X] {U V : X.Opens} (j : U.toScheme ⟶ PSpace σ)
    (hVU : V ≤ U) (t : σ → V.toScheme.Raw) (ht : ∀ k y, V.toScheme.RegAt y (t k))
    (hc : PSpace.HasCoords (X.homOfLE hVU ≫ j) t) (a : Γ(X, ⊤)) (ha : X.basicOpen a ≤ V) :
    ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x)) ∧
        PSpace.HasCoords (X.homOfLE (ha.trans hVU) ≫ j) (fun k ↦ (X.basicOpen a).ι.rawMap (s k)) := by
  let d := X.rawOf ⊤ a
  have hd : (1 : X.Line).Reg d := fun z ↦ (X.regOn_rawOf ⊤ a z trivial).line
  have aux (W : X.Opens) (e : W = X.unitOpen d) (h : W ≤ V) :
      ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
        PSpace.HasCoords (X.homOfLE (h.trans hVU) ≫ j) (fun k ↦ W.ι.rawMap (s k)) := by
    subst W
    have hcomp := hc.comp (X.homOfLE h)
    rw [Scheme.homOfLE_homOfLE_assoc] at hcomp
    exact clear_principal hd _ _ (fun k y ↦ (ht k _).map (X.homOfLE h) y) hcomp
  obtain ⟨s, hs, hcoords⟩ := aux _ (X.unitOpen_rawOf ⊤ a).symm ha
  obtain ⟨I, hI⟩ := Hartogs49Coords.coordinate_ideal s hs
  exact ⟨s, hs, I, hI, hcoords⟩

/-- A dense union of opens with regular scalar coordinates. Local charts are
chosen separately, and the disjoint family is allowed to be empty. -/
theorem exists_scalar_coords [IsAffine X] [IsLocallyNoetherian X] (U : X.Opens)
    (hd : Dense (U : Set X)) (j : U.toScheme ⟶ PSpace σ) :
    ∃ (V : X.Opens) (hVU : V ≤ U), Dense (V : Set X) ∧
      ∃ t : σ → V.toScheme.Raw, (∀ k y, V.toScheme.RegAt y (t k)) ∧
        PSpace.HasCoords (X.homOfLE hVU ≫ j) t := by
  have : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  let P (W : X.Opens) := ∀ h : W ≤ U, ∃ t : σ → W.toScheme.Raw,
    (∀ k y, W.toScheme.RegAt y (t k)) ∧ PSpace.HasCoords (X.homOfLE h ≫ j) t
  have localP (x : X) (hx : x ∈ U) (V : X.Opens) (hxV : x ∈ V) :
      ∃ W : X.Opens, x ∈ W ∧ W ≤ V ∧ W ≤ U ∧ P W := by
    have h : U ⊓ V ≤ U := inf_le_left
    obtain ⟨W, hW, hxW, _, s, hs, _, _, hc⟩ :=
      Hartogs49Coords.exists_coords_at (U ⊓ V) (X.homOfLE h ≫ j) x ⟨hx, hxV⟩
    rw [Scheme.homOfLE_homOfLE_assoc] at hc
    exact ⟨W, hxW, hW.trans inf_le_right, hW.trans h, fun _ ↦
      ⟨_, fun k y ↦ (hs k _).map W.ι y, hc⟩⟩
  obtain ⟨ι, _, V, hV, hdis, hdV⟩ := Disjoint49.exists_disjoint_dense X U hd P localP
  exact ⟨iSup V, iSup_le (fun i ↦ (hV i).1), hdV,
    glue_coords j V (fun i ↦ (hV i).1) hdis (fun i ↦ (hV i).2 (hV i).1)⟩

/-- A projective map on a dense open of a reduced Noetherian affine has global
scalar coordinates after shrinking to a dense open. Neither the source nor the
index type is assumed nonempty. -/
theorem exists_coords [IsAffine X] [IsLocallyNoetherian X] [AlgebraicGeometry.IsReduced X]
    (U : X.Opens) (hd : Dense (U : Set X)) (j : U.toScheme ⟶ PSpace σ) :
    ∃ (W : X.Opens) (hWU : W ≤ U), DenseRange W.ι ∧
      ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
        ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x)) ∧
          PSpace.HasCoords (X.homOfLE hWU ≫ j) (fun k ↦ W.ι.rawMap (s k)) := by
  obtain ⟨V, hVU, hdV, t, ht, hc⟩ := exists_scalar_coords U hd j
  obtain ⟨a, ha, hda⟩ := Dense49.exists_basicOpen V hdV
  refine ⟨X.basicOpen a, ha.trans hVU, ?_, coords_on_basicOpen j hVU t ht hc a ha⟩
  rw [DenseRange, (X.basicOpen a).range_ι]
  exact hda

#print axioms glue_coords
#print axioms clear_principal
#print axioms coords_on_basicOpen
#print axioms exists_scalar_coords
#check exists_coords
#print axioms exists_coords

end Positive.TheoremSix.Hartogs49Reduced
end
