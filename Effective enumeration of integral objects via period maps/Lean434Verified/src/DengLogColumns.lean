import DengLogContraction

/-! # The local matrix of the last logarithmic Higgs arrow

Its entries are recovered from the arrow, not passed in as a separate
matrix or an isomorphism of Hom modules. At interior points the equations
below are the ordinary partial derivatives of lifts, divided coordinates
occurring only in the change from `dlog` to `d`. At the bottom of the
grading no local equation for an outgoing arrow is necessary.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular AlgebraicBlocks HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n r m t : ℕ} {F : Cn n → Flag M} {p : ℤ}
    {u : Fin r → Cn n → V} {Y : SchFT ℂ} {D : Set Y.X} {x : Y.ratPt}
    {z : Fin n → Y.X.Os x.val.support}
    (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)

section Matrix
variable {W : Type} [AddCommGroup W] [Module ((HolSheaf Y.ratPt) x) W]
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) W) (f : Fin t → V)
    (w : W ⊗[(HolSheaf Y.ratPt) x] (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x))

def logEntry (i : Fin t) (k : Fin n) : ℂ :=
  fibreEval x ((e.tensorProduct (logCoframe hD c)).repr w (i,k))

omit [FiniteDimensional ℂ V] in
theorem eval_log_tensor (v : Cn n) :
    fibrePair (basisEval (fibreEval x) e f) (directional hD c v) w =
      ∑ k, v k • ∑ i, (logEntry hD c e w i k / x.val.evalOs (z k)) • f i := by
  let a := fibrePair (basisEval (fibreEval x) e f) (directional hD c v)
  let b := e.tensorProduct (logCoframe hD c)
  calc
    _ = a (∑ j, b.repr w j • b j) := congrArg a (b.sum_repr w).symm
    _ = _ := by
      rw [map_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a,b,map_smulₛₗ,Basis.tensorProduct_apply,fibrePair_tmul,basisEval_basis,
        directional_basis,smul_smul,logEntry]
      congr 1
      ring

omit [FiniteDimensional ℂ V] in
theorem eval_log_tensor_eq (A : Cn n →ₗ[ℂ] V)
    (h : ∀ k, ∑ i, logEntry hD c e w i k • f i = x.val.evalOs (z k) • A (Pi.single k 1))
    (hx : x.val.support ∉ D) (v : Cn n) :
    fibrePair (basisEval (fibreEval x) e f) (directional hD c v) w = A v := by
  rw [eval_log_tensor]
  have hh (k : Fin n) : (∑ i, (logEntry hD c e w i k / x.val.evalOs (z k)) • f i) =
      A (Pi.single k 1) := by
    simp_rw [div_eq_inv_mul,mul_smul]
    rw [← Finset.smul_sum, h, inv_smul_smul₀ (interior_ne hD c hx k)]
  simp_rw [hh, ← map_smul]
  rw [← map_sum]
  exact congrArg A (by simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using
    (Pi.basisFun ℂ (Fin n)).sum_repr v)
end Matrix

variable {E N : ModSh.{0,0,0} Y.X.𝒪} {l k : ℕ}
  {B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)}
  {θ : E.Hom (N.tensor (logCotangent Y.π D))} {S : E.Sub}
  {T : Type} [TopologicalSpace T] [Plots T] {y : T}
  {G : T → Matrix (Fin r) (Fin r) ℂ} {q : T → Cn n}
  (d : ∀ i : Fin (l+1), LocalArrow (B i.succ)
    ((B i.castSucc).tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D))))
  (J : Matched B (fun i => (d i).glue) k θ)

/-- No readout, tensor coordinates or holomorphic one-forms need be
supplied. The only differential comparison is at the finitely many
source basis vectors and ordinary coordinate directions. -/
theorem Matched.analytic_of_partials (hx : x.val.support ∉ D) (hq : HolAt q y)
    (hh : Horizontal (fun z ↦ (F z).fil) (q y))
    (hu : ∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i))
    (hi : LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))))
    (g : Basis (Fin m) ((HolSheaf Y.ratPt) x) (B J.index x))
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) (B (prev J.index) x))
    (s : Fin m → Cn n → V) (f : Fin t → V)
    (hs : ∀ j, IsSection (fun z ↦ (F z).fil) (q y) p (s j))
    (ht : ∀ j k, ∑ i, logEntry hD c e (chartMap d x J.index (g j)) i k • f i =
      x.val.evalOs (z k) • (F (q y)).Q (p-1) (fderiv ℂ (s j) (q y) (Pi.single k 1)))
    (hm : ∀ i, ∃ w ∈ localImage J.u x S, (F (q y)).Q p (u i (q y)) =
      ∑ j, fibreEval x (g.repr w j) • (F (q y)).Q p (s j (q y)))
    (he : ∀ᶠ z in 𝓝 y, G z = cols F p u (q z)) : J.AnalyticAtPoint M S r x G y := by
  let a := basisEval (fibreEval x) g (fun j => (F (q y)).Q p (s j (q y)))
  refine ⟨n,q,F,p,u,a,m,g,s,hq,hh,hu,hi,g.span_eq,hs,fun j => basisEval_basis _ _ _ j,?_,?_,he⟩
  · intro v
    refine ⟨fibrePair (basisEval (fibreEval x) e f) (directional hD c v),fun j => ?_⟩
    rw [← chartMap_eq]
    let A : Cn n →ₗ[ℂ] V := LinearMap.comp ((F (q y)).Q (p-1)) (fderiv ℂ (s j) (q y)).toLinearMap
    exact eval_log_tensor_eq hD c e f (chartMap d x J.index (g j)) A (fun k => ht j k) hx v
  · intro i
    obtain ⟨w,hw,hw'⟩ := hm i
    exact Submodule.subset_span ⟨w,hw,hw'.symm⟩

/-- The very last arrow allowed by the weight range is always zero
when the lower grade is absent. No lower chart or comparison is needed. -/
theorem Matched.analytic_of_lowest (hv : E.VB) (hq : HolAt q y)
    (hh : Horizontal (fun z ↦ (F z).fil) (q y))
    (hu : ∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i))
    (hi : LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))))
    (a : B J.index x →ₛₗ[fibreEval x] V)
    (ha : ∀ w, a w ∈ (F (q y)).grade p)
    (hbot : (F (q y)).grade (p-1) = ⊥)
    (hm : ∀ i, (F (q y)).Q p (u i (q y)) ∈ Submodule.span ℂ
      (a '' (localImage J.u x S : Set (B J.index x))))
    (he : ∀ᶠ z in 𝓝 y, G z = cols F p u (q z)) : J.AnalyticAtPoint M S r x G y := by
  refine J.analytic_of_fibre hv hq hh hu hi a ha (fun v => ⟨0,fun w => ?_⟩) hm he
  have hw : lowering F (q y) v (a w) ∈ (F (q y)).grade (p-1) :=
    lowering_degree _ _ _ _ _ (ha w)
  rw [hbot,Submodule.mem_bot] at hw
  exact hw.symm

#print axioms eval_log_tensor
#print axioms eval_log_tensor_eq
#print axioms Matched.analytic_of_partials
#print axioms Matched.analytic_of_lowest
end Positive.Active.Deng.BlockRead
end
