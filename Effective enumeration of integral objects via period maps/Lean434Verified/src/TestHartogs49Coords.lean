import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-! # Global scalar coordinates for a projective map after shrinking its domain

Shrink inside a chart first. Clearing the *same* power of a principal equation
in every coordinate changes the coordinates only by a unit on that open.
No normality or codimension hypothesis, and no extension of the map to X.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false

namespace Positive.TheoremSix.Hartogs49Coords

variable {X : Scheme.{0}} {σ : Type} [Finite σ]

/-- The finite coordinate family defines an actual ideal sheaf, not just its support. -/
theorem coordinate_ideal (s : σ → X.Raw) (hs : ∀ k x, X.RegAt x (s k)) :
    ∃ I : X.IdealSheafData, ∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x) := by
  let J := fun x : X ↦ Ideal.span (Set.range fun k ↦ s k x)
  have hJ (x : X) : FGAt x J := fgAt_span (s := s) (fun k ↦ hs k x)
  exact ⟨ofStalk J (fun x ↦ (hJ x).qcAt), fun x ↦ by rw [stalk_ofStalk]⟩

/-- On a principal open inside one chart, normalize there and clear denominators.
The twist is a power of the *unit* line, so the output is scalar on all of X. -/
theorem clear_chart [IsAffine X] {d : X.Raw} (hd : (1 : X.Line).Reg d)
    (f : (X.unitOpen d).toScheme ⟶ PSpace σ) (i : σ) (hi : ∀ y, f y ∈ PSpace.chart i) :
    ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
      PSpace.HasCoords f (fun k ↦ (X.unitOpen d).ι.rawMap (s k)) := by
  let W := X.unitOpen d
  let r (k : σ) := f.rawMap (PSpace.X k)
  have hr : PSpace.HasCoords f r := PSpace.hasCoords_pull_X f
  have unit : IsUnit (r i) := Pi.isUnit_iff.mpr fun y ↦ (hr.mem_chart i y).mp (hi y)
  let u := unit.unit
  have hu : (f.lineMap (PSpace.O1 σ)).Reg u.val := (PSpace.reg_X i).pull f
  let t (k : σ) := u⁻¹.val * r k
  have lift (k : σ) : ∃ w : X.Raw, X.RegOn W w ∧ W.ι.rawMap w = t k := by
    obtain ⟨w, e⟩ := W.ι.rawMap_surjective (t k)
    refine ⟨w, ?_, e⟩
    intro x hx
    apply (W.ι.regAt_rawMap_iff ⟨x, hx⟩ w).mp
    rw [e]
    exact (hu _).frame_iff'.mp (((PSpace.reg_X k).pull f) _)
  choose w hw ew using lift
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun k ↦ hd.eventually_extend_func (hw k)).exists
  simp only [one_pow] at hn
  choose s hs es _ using hn
  refine ⟨s, fun k x ↦ (hs k x).scheme, ?_⟩
  have ud : IsUnit (W.ι.rawMap d) := Pi.isUnit_iff.mpr fun y ↦
    (hd.mem_unitOpen.mp y.2).map (W.ι.mapOs y)
  have eq (k : σ) : W.ι.rawMap (s k) = (W.ι.rawMap d)^n * t k := by
    rw [← ew k, ← map_pow, ← map_mul]
    funext y
    rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, es k (W.ι y) y.2,
      Pi.mul_apply, Pi.pow_apply]
  exact (hr.scale u⁻¹).scale_of (ud.pow n).unit (fun k ↦ (eq k).symm)

/-- The small open can be principal and can contain any prescribed point of U. -/
theorem exists_coords_at [IsAffine X] (U : X.Opens) (j : U.toScheme ⟶ PSpace σ)
    (x : X) (hx : x ∈ U) :
    ∃ (W : X.Opens) (hWU : W ≤ U), x ∈ W ∧ (∃ d : Γ(X, ⊤), W = X.basicOpen d) ∧
      ∃ s : σ → X.Raw, (∀ k z, X.RegAt z (s k)) ∧
        ∃ I : X.IdealSheafData, (∀ z, I.stalk z = Ideal.span (Set.range fun k ↦ s k z)) ∧
          PSpace.HasCoords (X.homOfLE hWU ≫ j) (fun k ↦ W.ι.rawMap (s k)) := by
  obtain ⟨i, hi⟩ := PSpace.exists_mem_chart (j ⟨x, hx⟩)
  let V : X.Opens := ⟨U.ι '' (j ⁻¹' (PSpace.chart i : Set _)),
    U.ι.isOpenMap _ ((PSpace.chart i).isOpen.preimage j.continuous)⟩
  have hxV : x ∈ V := ⟨⟨x, hx⟩, hi, rfl⟩
  obtain ⟨a, ha, hxa⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := V) ⟨x, hxV⟩ trivial
  let d := X.rawOf ⊤ a
  let W := X.unitOpen d
  have eq : W = X.basicOpen a := X.unitOpen_rawOf ⊤ a
  have hWV : W ≤ V := eq.le.trans ha
  have hWU : W ≤ U := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := hWV hz
    exact y.2
  have hc (y : W.toScheme) : (X.homOfLE hWU ≫ j) y ∈ PSpace.chart i := by
    obtain ⟨z, hz, ez⟩ := hWV (show W.ι y ∈ W from y.2)
    have ey : X.homOfLE hWU y = z := U.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ez])
    rw [Scheme.Hom.comp_apply, ey]
    exact hz
  have hd : (1 : X.Line).Reg d := fun z ↦ (X.regOn_rawOf ⊤ a z trivial).line
  obtain ⟨s, hs, hcoords⟩ := clear_chart hd (X.homOfLE hWU ≫ j) i hc
  obtain ⟨I, hI⟩ := coordinate_ideal s hs
  exact ⟨W, hWU, by rw [eq]; exact hxa, ⟨a, eq⟩, s, hs, I, hI, hcoords⟩

/-- Output in the argument order of `Incidence49.dominate`. Only irreducibility
is needed for density, in particular the statement applies to integral affine X. -/
theorem exists_coords [IsAffine X] [IrreducibleSpace X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) (j : U.toScheme ⟶ PSpace σ) :
    ∃ (W : X.Opens) (hWU : W ≤ U), (W : Set X).Nonempty ∧ DenseRange W.ι ∧
      ∃ s : σ → X.Raw, (∀ k x, X.RegAt x (s k)) ∧
        ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span (Set.range fun k ↦ s k x)) ∧
          PSpace.HasCoords (X.homOfLE hWU ≫ j) (fun k ↦ W.ι.rawMap (s k)) := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨W, hWU, hxW, _, h⟩ := exists_coords_at U j x hx
  refine ⟨W, hWU, ⟨x, hxW⟩, ?_, h⟩
  rw [DenseRange, W.range_ι]
  exact W.isOpen.dense ⟨x, hxW⟩

#print axioms coordinate_ideal
#print axioms clear_chart
#print axioms exists_coords_at
#print axioms exists_coords

end Positive.TheoremSix.Hartogs49Coords
end
