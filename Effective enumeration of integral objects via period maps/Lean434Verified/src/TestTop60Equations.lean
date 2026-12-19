import TestTop60Axis
import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.TopSite.Local

/-! The ordinary-to-log map over the identity, and the ideal of the full
boundary computed using only the components through a given point. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 350000

/-- Over the scheme identity the map of stalks is only propositionally the identity. -/
def alongId {X : Scheme.{0}} {M N : ModSh.{0,0,0} X.𝒪}
    (f : ModSh.Map (𝟙 X : X ⟶ X).map𝒪 M N) : M.Hom N where
  stalk x := { toFun := f x
               map_add' := map_add (f x)
               map_smul' := by
                 intro r m
                 refine (map_smulₛₗ (f x) r m).trans ?_
                 change (𝟙 X : X ⟶ X).mapOs x r • f x m = r • f x m
                 rw [Scheme.Hom.id_mapOs]
                 rfl }
  good := by
    intro U s hs
    exact f.good (hs.pull (𝟙 X : X ⟶ X).cts)

variable {K : Type} [Field K] (B : SNC K)

abbrev plainForms (d : ℕ) : ModSh.{0,0,0} B.bar.X.𝒪 :=
  ((LogFam.ofSFT (Sp K)).obj B.bar).diff.piece d

/-- Ordinary forms to logarithmic forms on the *same* scheme. -/
def toLog (d : ℕ) : (plainForms B d).Hom (logForms B d) :=
  alongId (B.logForget.allows.pieceMap (d : ℤ))

lemma toLog_wedge (x : B.bar.X) {d : ℕ}
    (v : Fin d → (((LogFam.ofSFT (Sp K)).obj B.bar).diff.stalk x).Omega) :
    toLog B d x ((((LogFam.ofSFT (Sp K)).obj B.bar).diff.stalk x).wedge d v) =
      (B.family.diff.stalk x).wedge d ((B.logForget.allows x).omegaMap ∘ v) :=
  (B.logForget.allows x).pieceMap_wedge v

/-- Each labelled component occurs once; no choice of equations in this definition. -/
def boundaryIdeal : B.bar.X.IdealSheafData :=
  let _ := Fintype.ofFinite B.Label
  ∏ i, B.D i

lemma boundary_cartier : (boundaryIdeal B).IsCartier := by
  let _ := Fintype.ofFinite B.Label
  exact isCartier_prod (s := Finset.univ) fun i _ ↦ B.snc.isCartier i

lemma boundary_stalk (x : B.bar.X) [ft : Fintype (Scheme.Hom.active x B.D)]
    (t : Scheme.Hom.active x B.D → B.bar.X.Os x)
    (ht : ∀ i : Scheme.Hom.active x B.D, (B.D i).stalk x = Ideal.span {t i}) :
    (boundaryIdeal B).stalk x = Ideal.span {∏ i, t i} := by
  classical
  let _ := Fintype.ofFinite B.Label
  let p := fun i ↦ x ∈ (B.D i).support
  change (∏ i, B.D i).stalk x = _
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  let F := fun i ↦ (B.D i).stalk x
  have ef : ∏ i ∈ Finset.univ.filter p, F i = ∏ i, F i := by
    refine Finset.prod_subset (Finset.filter_subset ..) ?_
    intro i hi hn
    rw [Ideal.one_eq_top]
    exact not_not.mp fun h ↦ hn (Finset.mem_filter.mpr ⟨hi,(mem_support_iff_stalk_ne_top ..).mpr h⟩)
  have eq := Finset.prod_subtype (p := p) (F := ft) (Finset.univ.filter p) (fun i ↦ by simp) F
  exact ef.symm.trans (eq.trans (Finset.prod_congr rfl fun i _ ↦ ht i))

end Q478.Top60
