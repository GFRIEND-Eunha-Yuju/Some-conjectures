import ArcSheetTest
import DeepRegularSearch

/-! # A pullback bridge from finite axes to one-sheet search

The finite-axis criterion is used here in its strong form: it identifies the
selected divisor with the full inverse image of the downstairs test set.  The
resulting logarithmic comparison is then fed directly to the twisted
single-sheet search, without an eventual choice of a new exponent.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection LogPullback
attribute [local instance] discreteGL discreteGL_spec
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P}

namespace SheetModel
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} {D : Set Y.X}
    (B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

/-- The full inverse-image identity alone is sufficient for the logarithmic
Jacobian comparison on one sheet. -/
theorem log_eff_of_divisor_eq_preimage
    [Smooth Y.π] [PreconnectedSpace Y.X] (hd : NC Y.π D)
    (heq : B.boundary.divisor = B.μ.hom ⁻¹' D) :
    Eff (logCanonical (B.μ.hom ≫ Y.π) B.boundary.divisor /
      B.μ.hom.lineMap (logCanonical Y.π D)) := by
  have := B.integral
  have := B.irr
  have := B.inc
  have := B.et
  have := B.boundary.crossings.smooth
  have hpre : B.μ.hom ⁻¹' D ⊆ B.boundary.divisor := by
    rw [heq]
  apply eff_of_support B.μ.hom rfl hd B.boundary.crossings.nc hpre
  let x := Classical.arbitrary B.C.X
  have : Etale (B.w.hom ≫ B.μ.hom) := by
    rw [← B.square.w]
    infer_instance
  refine ⟨B.w.hom x, ((B.w.hom ≫ B.μ.hom).etaleAt x).of_open, fun he => ?_⟩
  have hsub := B.boundary.subset he
  rw [complement_of_square B.square] at hsub
  exact hsub (Set.mem_range_self _)

/-- Finite axes, together with a disc test, give the full inverse-image
identity and hence a comparison without exposing the auxiliary quotient map. -/
theorem comparison_of_finite_axes
    [Smooth Y.π] [PreconnectedSpace Y.X] (r : F.Restriction)
    {ι : Type} {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I)
    (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    (U : TorusFamily j I ((Set.range j.hom)ᶜ \ D))
    (p : ∀ c, Path r.o (U.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (r.monodromy (basedAxes (U.torus c) (p c) i)))
    (tf : TorsionFreeOn r.monodromy (B.v ≫ π))
    (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ)
    (dt : DiscTest F.B F.C.covering F.C.laws j D) :
    B.boundary.divisor = B.μ.hom ⁻¹' D ∧ B.Comparison (logCanonical Y.π D) 1 := by
  letI := B.integral
  have hj : NC Y.π (Set.range j.hom)ᶜ := by
    exact SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from
      ⟨ι, I, hs, he⟩)
  have heq := r.divisor_eq_preimage B r.monodromy
    (MonoidHom.id (F.C.loopGroup r.b)) (by simp) tf hj hd hoff dt
    (fun _ c _ => SheetTest.arcFinite_of_finite_axes hs he r.monodromy U p fin c)
  have hE := B.log_eff_of_divisor_eq_preimage hd heq
  have hcmp : B.Comparison (logCanonical Y.π D) 1 := by
    unfold Comparison
    rw [pow_one]
    exact approximable_of_qEff hE.qEff
  exact ⟨heq, hcmp⟩

end SheetModel

namespace SelectedFrame.Restriction
variable {Y : SchFT ℂ} {D : Set Y.X}

/-- A twisted sheet with a finite-axis certificate is already a valid deep
comparison at exponent one. -/
theorem DeepComparison.of_twisted_finite_axes
    (r : F.Restriction) (W : WindowCompletion P.O)
    {ι : Type} {I : ι → W.T.X.IdealSheafData}
    (hs : W.T.π.SNC I)
    (he : ∀ y, y ∈ (Set.range W.j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {D : Set W.T.X}
    [Smooth W.T.π] [PreconnectedSpace W.T.X] (U : TorusFamily W.j I ((Set.range W.j.hom)ᶜ \ D))
    (p : ∀ c, Path r.o (U.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (r.monodromy (basedAxes (U.torus c) (p c) i)))
    (T : r.Twisted W (logCanonical W.T.π D) 1)
    (hd : NC W.T.π D) (hoff : D ⊆ (Set.range W.j.hom)ᶜ)
    (dt : DiscTest F.B F.C.covering F.C.laws W.j D) :
    F.DeepComparison := by
  refine ⟨r, W, logCanonical W.T.π D, 1, T, 1, by decide, by omega, ?_⟩
  exact (SheetModel.comparison_of_finite_axes T.B r hs he U p fin T.on_sheet hd hoff dt).2

/-- A single SNC completion, a big logarithmic line, the finite-axis test and
one disc test suffice to enter the deep single-sheet search. -/
theorem deepComparison_of_finite_axes
    (r : F.Restriction) (W : WindowCompletion P.O)
    {ι : Type} {I : ι → W.T.X.IdealSheafData}
    (hs : W.T.π.SNC I)
    (he : ∀ y, y ∈ (Set.range W.j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {D : Set W.T.X}
    [Smooth W.T.π] [PreconnectedSpace W.T.X] (U : TorusFamily W.j I ((Set.range W.j.hom)ᶜ \ D))
    (p : ∀ c, Path r.o (U.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (r.monodromy (basedAxes (U.torus c) (p c) i)))
    (hd : NC W.T.π D) (hoff : D ⊆ (Set.range W.j.hom)ᶜ)
    (dt : DiscTest F.B F.C.covering F.C.laws W.j D)
    (big : Big (logCanonical W.T.π D)) :
    F.DeepComparison := by
  obtain ⟨T⟩ := r.exists_twisted W big 1
  exact DeepComparison.of_twisted_finite_axes r W hs he U p fin T hd hoff dt

/-- On the canonical maximal test boundary, SNC, closedness, containment in
 the boundary, and the disc test are automatic. Only finite-order tests on
the finitely many complementary normal axes remain as local input. -/
theorem deepComparison_of_finite_axes_on_maxBoundary
    (r : F.Restriction) (W : WindowCompletion P.O)
    [PreconnectedSpace W.T.X] (A : BoundaryTori W.j)
    (U : TorusFamily W.j A.I ((Set.range W.j.hom)ᶜ \ F.maxBoundary A))
    (p : ∀ c, Path r.o (U.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (r.monodromy (basedAxes (U.torus c) (p c) i)))
    (big : Big (logCanonical W.T.π (F.maxBoundary A))) :
    F.DeepComparison := by
  obtain ⟨T⟩ := r.exists_twisted W big 1
  exact DeepComparison.of_twisted_finite_axes r W A.hs A.support U p fin T
    (F.maxBoundary_snc A).nc (F.maxBoundary_off A) (F.maxBoundary_discTest A)

#print axioms SheetModel.log_eff_of_divisor_eq_preimage
#print axioms SheetModel.comparison_of_finite_axes
#print axioms SelectedFrame.Restriction.DeepComparison.of_twisted_finite_axes
#print axioms SelectedFrame.Restriction.deepComparison_of_finite_axes
#print axioms SelectedFrame.Restriction.deepComparison_of_finite_axes_on_maxBoundary
end SelectedFrame.Restriction
end Positive.Active
end
