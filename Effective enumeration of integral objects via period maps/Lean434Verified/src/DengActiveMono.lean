import DengActiveCoframe

/-! # Tensoring the inclusion of active logarithmic differentials

The inclusion stays injective on analytic stalks with locally free coefficients.
Where the reduced boundary germs agree it is an isomorphism, even with arbitrary
coefficients. In particular this holds away from the full boundary.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.logCotangent

namespace Positive.Active.Deng.BlockRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000

variable {Y : SchFT ℂ} {D E : Set Y.X}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "ΩD" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)
local notation "ΩE" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)

/-- Keep the coefficient sheaf fixed, and enlarge only the logarithmic boundary. -/
def activeTensor (s : D ⊆ E) (P : ModSh.{0,0,0} (𝓐)) :
    (P.tensor (ΩD)).Hom (P.tensor (ΩE)) :=
  (ModSh.Hom.id P).tensor (activeToFull s)

theorem activeTensor_stalk (s : D ⊆ E) (P : ModSh.{0,0,0} (𝓐)) (x : Y.ratPt) :
    activeTensor s P x = (activeToFull s x).lTensor (P x) := rfl

theorem activeTensor_injective (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (P : ModSh.{0,0,0} (𝓐)) (hP : P.VB) (x : Y.ratPt) :
    Function.Injective (activeTensor s P x) := by
  have := (hP x).free
  rw [activeTensor_stalk]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (activeToFull_injective s hD hE x)

/-- Restrict both reduced ideals to the same open neighbourhood and reflect
    equality along its open immersion. No global equality of supports is needed. -/
theorem boundaryIdeal_stalk_eq_of_eventuallyEq {X : Scheme.{0}} {A B : Set X} {p : X}
    (h : A =ᶠ[𝓝 p] B) : (boundaryIdeal A).stalk p = (boundaryIdeal B).stalk p := by
  obtain ⟨u, hu, ho, hp⟩ := mem_nhds_iff.mp (eventuallyEqSet_iff.mp h)
  let U : X.Opens := ⟨u, ho⟩
  have he : U.ι ⁻¹' A = U.ι ⁻¹' B := Set.ext fun y ↦ hu y.property
  let y : U := ⟨p, hp⟩
  change (boundaryIdeal A).stalk (U.ι y) = (boundaryIdeal B).stalk (U.ι y)
  apply ideal_map_injective U.ι y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, ← boundaryIdeal_comap, he]

/-- In a common log chart even the nonunit axes give matching log basis vectors:
    cancel the regular coordinate on the stalk, not its value on the fibre. -/
theorem activeToFull_logCoframe (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    {x : Y.ratPt} {n : ℕ} {z : Fin n → Y.X.Os x.val.support}
    (c : IsLogChart Y.π D x.val.support z) (e : IsLogChart Y.π E x.val.support z) (i : Fin n) :
    activeToFull s x (logCoframe hD c i) = logCoframe hE e i := by
  have hd := dx_α Y.π D (logChartSection hD.nc c i)
  have he := dx_α Y.π E (logChartSection hE.nc e i)
  rw [logChartSection_eq] at hd he
  have h := activeToFull_dx s x (z i)
  rw [hd, he, map_smulₛₗ, map_smul (activeToFull s x), map_smulₛₗ,
    ← logCoframe_apply hD c, ← logCoframe_apply hE e] at h
  have := Module.Free.of_basis (logCoframe hE e)
  exact (regular_an_coordinate e.chart i).smul_right_injective _ h

/-- With equal support germs the change of log coframe is invertible. -/
theorem activeToFull_bijective_of_eventuallyEq (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (x : Y.ratPt) (h : D =ᶠ[𝓝 x.val.support] E) : Function.Bijective (activeToFull s x) := by
  obtain ⟨z, e⟩ := hE.exists_logChart x.val.support rfl
  have c : IsLogChart Y.π D x.val.support z :=
    ⟨e.chart, (boundaryIdeal_stalk_eq_of_eventuallyEq h).trans e.eqn⟩
  let f := (logCoframe hD c).equiv (logCoframe hE e) (Equiv.refl _)
  have hf : activeToFull s x = f.toLinearMap := by
    apply (logCoframe hD c).ext
    intro i
    exact (activeToFull_logCoframe s hD hE c e i).trans
      ((logCoframe hD c).equiv_apply i (logCoframe hE e) (Equiv.refl _)).symm
  rw [hf]
  exact f.bijective

/-- Tensoring an isomorphism here needs no flatness of the coefficient stalk. -/
theorem activeTensor_bijective_of_eventuallyEq (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (P : ModSh.{0,0,0} (𝓐)) (x : Y.ratPt) (h : D =ᶠ[𝓝 x.val.support] E) :
    Function.Bijective (activeTensor s P x) := by
  let f := LinearEquiv.ofBijective _ (activeToFull_bijective_of_eventuallyEq s hD hE x h)
  exact (f.lTensor (P x)).bijective

theorem activeTensor_surjective_of_eventuallyEq (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (P : ModSh.{0,0,0} (𝓐)) (x : Y.ratPt) (h : D =ᶠ[𝓝 x.val.support] E) :
    Function.Surjective (activeTensor s P x) :=
  (activeTensor_bijective_of_eventuallyEq s hD hE P x h).2

theorem activeTensor_surjective (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (P : ModSh.{0,0,0} (𝓐)) (x : Y.ratPt) (hx : x.val.support ∉ E) :
    Function.Surjective (activeTensor s P x) := by
  apply activeTensor_surjective_of_eventuallyEq s hD hE P x
  apply eventuallyEqSet_iff.mpr
  filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hx] with p hp
  exact ⟨fun ha ↦ s ha, fun hb ↦ (hp hb).elim⟩

#print axioms activeTensor
#print axioms activeTensor_injective
#print axioms boundaryIdeal_stalk_eq_of_eventuallyEq
#print axioms activeToFull_logCoframe
#print axioms activeToFull_bijective_of_eventuallyEq
#print axioms activeTensor_bijective_of_eventuallyEq
#print axioms activeTensor_surjective_of_eventuallyEq
#print axioms activeTensor_surjective

end Positive.Active.Deng.BlockRead
