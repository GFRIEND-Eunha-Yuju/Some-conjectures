import DengLogFrameVB

/-! # Compatibility from the actual period differential

Over the interior the coordinate contractions detect every component of
an analytic logarithmic tensor modulo the maximal ideal. Thus regular
columns representing the partial derivatives of local lifts automatically
agree on overlaps. The lifts may be chosen separately for every source
basis element, with no prescribed transition matrix between them. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular AlgebraicBlocks HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n t : ℕ} {Y : SchFT ℂ} {D : Set Y.X} {x : Y.ratPt}
    {z : Fin n → Y.X.Os x.val.support}
    (hD : SNC Y.π D) (c : IsLogChart Y.π D x.val.support z)

section Detect
variable {W : Type} [AddCommGroup W] [Module ((HolSheaf Y.ratPt) x) W]
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) W) (f : Fin t → V)
    (w u : W ⊗[(HolSheaf Y.ratPt) x] (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x))

theorem detect_log_tensor (hx : x.val.support ∉ D) (hi : LinearIndependent ℂ f)
    (h : ∀ k : Fin n, fibrePair (basisEval (fibreEval x) e f) (directional hD c (Pi.single k 1)) w =
      fibrePair (basisEval (fibreEval x) e f) (directional hD c (Pi.single k 1)) u)
    (r : (W ⊗[(HolSheaf Y.ratPt) x] (((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)) x))
      →ₛₗ[fibreEval x] ℂ) : r w = r u := by
  have he (k : Fin n) (i : Fin t) : logEntry hD c e w i k = logEntry hD c e u i k := by
    have hh := h k
    rw [eval_log_tensor,eval_log_tensor] at hh
    simp only [Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true] at hh
    exact (div_left_inj' (interior_ne hD c hx k)).mp
      (Fintype.linearIndependent_iffₛ.mp hi (fun j => logEntry hD c e w j k / x.val.evalOs (z k))
        (fun j => logEntry hD c e u j k / x.val.evalOs (z k)) hh i)
  let b := e.tensorProduct (logCoframe hD c)
  calc
    r w = r (∑ j, b.repr w j • b j) := congrArg r (b.sum_repr w).symm
    _ = r (∑ j, b.repr u j • b j) := by
      rw [map_sum,map_sum]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i,k⟩ _
      rw [map_smulₛₗ,map_smulₛₗ]
      exact congrArg (fun a : ℂ => a • r (b (i,k))) (he k i)
    _ = _ := congrArg r (b.sum_repr u)
end Detect

variable [FiniteDimensional ℂ V] {M : Model V} {F : Cn n → Flag M} {q : Cn n} {p : ℤ}
    {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (A : LocalMatrix P (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D))))
    (a : P x →ₛₗ[fibreEval x] V)
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) (B x)) (f : Fin t → V)

/-- The differential equation need be checked only on the given columns,
not on every section of the source sheaf. -/
theorem lowering_of_columns (hx : x.val.support ∉ D) (hA : x ∈ A.U)
    (hh : Horizontal (fun y => (F y).fil) q)
    (s : Fin A.n → Cn n → V) (hs : ∀ j, IsSection (fun y => (F y).fil) q p (s j))
    (ha : ∀ j, a (A.v j x) = (F q).Q p (s j q))
    (ht : ∀ j k, ∑ i, logEntry hD c e (A.col j x) i k • f i =
      x.val.evalOs (z k) • (F q).Q (p-1) (fderiv ℂ (s j) q (Pi.single k 1)))
    (v : Cn n) (w : P x) : lowering F q v (a w) =
      fibrePair (basisEval (fibreEval x) e f) (directional hD c v) (A.map x w) := by
  have hg : Submodule.span ((HolSheaf Y.ratPt) x) (Set.range fun j => A.v j x) = ⊤ := by
    obtain ⟨b,hb⟩ := A.basis x hA
    simp_rw [← hb]
    exact b.span_eq
  refine lowering_of_generators hh hg hs ha v (fun j => ?_) w
  rw [A.map_v hA j]
  let T : Cn n →ₗ[ℂ] V := LinearMap.comp ((F q).Q (p-1)) (fderiv ℂ (s j) q).toLinearMap
  exact eval_log_tensor_eq hD c e f (A.col j x) T (ht j) hx v

variable {ι : Type} (C : ι → LocalMatrix P
  (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D))))

/-- Pointwise data in one common coordinate system for the period map.
No equality of morphisms, on or off the boundary, occurs here. -/
def ReadsPartials (M : Model V) (x : Y.ratPt) : Prop :=
  ∃ (n t : ℕ) (z : Fin n → Y.X.Os x.val.support) (c : IsLogChart Y.π D x.val.support z)
    (F : Cn n → Flag M) (q : Cn n) (p : ℤ) (a : P x →ₛₗ[fibreEval x] V)
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) (B x)) (f : Fin t → V),
    Horizontal (fun y => (F y).fil) q ∧ LinearIndependent ℂ f ∧
    ∀ i, x ∈ (C i).U → ∃ s : Fin (C i).n → Cn n → V,
      (∀ j, IsSection (fun y => (F y).fil) q p (s j)) ∧
      (∀ j, a ((C i).v j x) = (F q).Q p (s j q)) ∧
      (∀ j k, ∑ b, logEntry hD c e ((C i).col j x) b k • f b =
        x.val.evalOs (z k) • (F q).Q (p-1) (fderiv ℂ (s j) q (Pi.single k 1)))

theorem compatible_of_partials
    (hr : ∀ x : Y.ratPt, x.val.support ∉ D → ReadsPartials hD C M x) :
    LocalMatrix.Compatible C D := by
  intro i j x hi hj hx k r
  obtain ⟨n,t,z,c,F,q,p,a,e,f,hh,hf,h⟩ := hr x hx
  obtain ⟨s,hs,ha,ht⟩ := h i hi
  obtain ⟨s',hs',ha',ht'⟩ := h j hj
  rw [← (C i).map_v hi k]
  apply detect_log_tensor hD c e f _ _ hx hf _ r
  intro b
  exact (lowering_of_columns hD c (C i) a e f hx hi hh s hs ha ht _ _).symm.trans
    (lowering_of_columns hD c (C j) a e f hx hj hh s' hs' ha' ht' _ _)

def differentialArrow (hB : B.VB) (cover : ∀ x, ∃ i, x ∈ (C i).U)
    (hr : ∀ x : Y.ratPt, x.val.support ∉ D → ReadsPartials hD C M x) :
    LocalArrow P (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D))) :=
  LocalMatrix.arrow C hD (hB.tensor (logPull_vb hD)) cover (compatible_of_partials hD C hr)

theorem differentialArrow_col (hB : B.VB) (cover : ∀ x, ∃ i, x ∈ (C i).U)
    (hr : ∀ x : Y.ratPt, x.val.support ∉ D → ReadsPartials hD C M x)
    (i : ι) (hi : x ∈ (C i).U) (k : Fin (C i).n) :
    (differentialArrow hD C hB cover hr).glue x ((C i).v k x) = (C i).col k x :=
  LocalMatrix.arrow_col C hD _ cover (compatible_of_partials hD C hr) i hi k

#print axioms detect_log_tensor
#print axioms lowering_of_columns
#print axioms compatible_of_partials
#print axioms differentialArrow
#print axioms differentialArrow_col
end Positive.Active.Deng.BlockRead
end
