import DengAnalyticRead
import DengAlgebraicBlocks

/-! # Computing the analytic determinant test on charts

Contraction is the tensor of two residue-field evaluations. For a
logarithmic chart it suffices to compare the graph derivative with this
tensor on each local arrow (or only on a spanning set). The bottom
has no chart and its comparison has no nonzero target. Finite source
generators are obtained on the analytic stalk by base change. Their
holomorphic lifts are supplied by horizontality.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000
namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular AlgebraicBlocks HodgeAdapter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n r : ℕ} {F : Cn n → Flag M} {z : Cn n} {p : ℤ}
    {u : Fin r → Cn n → V}

section Pair
variable {R W U : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup U] [Module R U] {σ : R →+* ℂ}
    (b : W →ₛₗ[σ] V) (t : U →ₛₗ[σ] ℂ)

def fibrePair : (W ⊗[R] U) →ₛₗ[σ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map b t)

omit [FiniteDimensional ℂ V] in
@[simp] theorem fibrePair_tmul (w : W) (v : U) :
    fibrePair b t (w ⊗ₜ[R] v) = t v • b w := by
  change (TensorProduct.rid ℂ V) (TensorProduct.map b t (w ⊗ₜ[R] v)) = _
  rw [TensorProduct.map_tmul,TensorProduct.rid_tmul]

omit [FiniteDimensional ℂ V] in
/-- Evaluating a local matrix requires no extension of a functional on
its range. This also handles an empty sum. -/
theorem fibrePair_sum {ι : Type} (s : Finset ι) (w : ι → W) (v : ι → U) :
    fibrePair b t (∑ j ∈ s, w j ⊗ₜ[R] v j) = ∑ j ∈ s, t (v j) • b (w j) := by
  simp only [map_sum,fibrePair_tmul]

/-- Semilinear evaluation of a germ specified in local coordinates. -/
def basisEval {m : ℕ} (σ : R →+* ℂ) (e : Basis (Fin m) R W) (f : Fin m → V) : W →ₛₗ[σ] V where
  toFun x := ∑ i, σ (e.repr x i) • f i
  map_add' x y := by simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
    mul_smul, Finset.smul_sum]

omit [FiniteDimensional ℂ V] in
@[simp] theorem basisEval_basis {m : ℕ} (σ : R →+* ℂ) (e : Basis (Fin m) R W)
    (f : Fin m → V) (i : Fin m) : basisEval σ e f (e i) = f i := by
  change ∑ j, σ (e.repr (e i) j) • f j = _
  simp [e.repr_self, Finsupp.single_apply]
end Pair

section Charts
variable {Y : SchFT ℂ} {L : ModSh.{0,0,0} Y.X.𝒪} {l : ℕ}
  {B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {x : Y.ratPt}
  (D : ∀ i : Fin (l+1), LocalArrow (B i.succ)
    ((B i.castSucc).tensor ((Y.π.anHolMap cxPt).pullMod L)))

/-- The same index recursion is used for the local chart and the
terminal arrow. At the bottom the representative is zero. -/
def chartMap (x : Y.ratPt) (j : Fin (l+2)) :
    B j x →ₗ[(HolSheaf Y.ratPt) x] ((B (prev j)).tensor ((Y.π.anHolMap cxPt).pullMod L)) x :=
  Fin.cases (motive := fun i => B i x →ₗ[(HolSheaf Y.ratPt) x]
    ((B (prev i)).tensor ((Y.π.anHolMap cxPt).pullMod L)) x)
    0 (fun i => (D i).map ((D i).cover x).choose x) j

theorem chartMap_eq (x : Y.ratPt) (j : Fin (l+2)) :
    chartMap D x j = outgoing B (fun i => (D i).glue) j x := by
  induction j using Fin.cases with
  | zero => rfl
  | succ i => exact ((D i).glue_eq _ x ((D i).cover x).choose_spec).symm

theorem chartMap_succ (i : Fin (l+1)) (k : (D i).Index) (hx : x ∈ (D i).U k) :
    chartMap D x i.succ = (D i).map k x := by
  exact (D i).overlap _ _ _ ((D i).cover x).choose_spec hx
end Charts

variable {Y : SchFT ℂ} {L E N : ModSh.{0,0,0} Y.X.𝒪} {l k : ℕ}
  {B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps B L}
  {θ : E.Hom (N.tensor L)} (W : Matched B d k θ) {S : E.Sub}
  {T : Type} [TopologicalSpace T] [Plots T] {x : Y.ratPt} {y : T}
  {G : T → Matrix (Fin r) (Fin r) ℂ} {q : T → Cn n}

/-- A spanning set is not input to this theorem. Only a local
identification of the Higgs operator after fibrewise contraction is
used, not the choice of a differential equation for moving generators. -/
theorem Matched.analytic_of_fibre (hv : E.VB) (hq : HolAt q y)
    (hh : Horizontal (fun z ↦ (F z).fil) (q y))
    (hu : ∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i))
    (hi : LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))))
    (a : B W.index x →ₛₗ[fibreEval x] V)
    (ha : ∀ w, a w ∈ (F (q y)).grade p)
    (hd : ∀ v, ∃ b : ((B (prev W.index)).tensor ((Y.π.anHolMap cxPt).pullMod L)) x →ₛₗ[fibreEval x] V,
      ∀ w, b (outgoing B d W.index x w) = lowering F (q y) v (a w))
    (hm : ∀ i, (F (q y)).Q p (u i (q y)) ∈ Submodule.span ℂ
      (a '' (localImage W.u x S : Set (B W.index x))))
    (he : ∀ᶠ z in 𝓝 y, G z = cols F p u (q z)) : W.AnalyticAtPoint M S r x G y := by
  have hf := (W.source.vb hv x).free
  have hfin := (W.source.vb hv x).finite
  let g := Module.finBasis ((HolSheaf Y.ratPt) x) (B W.index x)
  have lift (j : Fin (finrank ((HolSheaf Y.ratPt) x) (B W.index x))) :
      ∃ s, IsSection (fun z ↦ (F z).fil) (q y) p s ∧ a (g j) = (F (q y)).Q p (s (q y)) := by
    obtain ⟨s,hs,hs',_⟩ := hh.lift p _ (ha (g j)).1
    exact ⟨s,hs,by rw [hs', Q_on_grade _ _ (ha _), ite_eq_left rfl]⟩
  choose s hs ha' using lift
  refine ⟨n,q,F,p,u,a,_,g,s,hq,hh,hu,hi,g.span_eq,hs,ha',?_,hm,he⟩
  intro v
  obtain ⟨b,hb⟩ := hd v
  exact ⟨b,fun j => by rw [hb,ha',lowering_section hh (hs j)]⟩

section Matrix
variable (D : ∀ i : Fin (l+1), LocalArrow (B i.succ)
    ((B i.castSucc).tensor ((Y.π.anHolMap cxPt).pullMod L)))
    (J : Matched B (fun i => (D i).glue) k θ)

/-- The input is a matrix of holomorphic one-forms in a pair of bases,
not a pair of semilinear readouts. Contraction on the whole tensor and
its compatibility with the glued arrow follow from the matrix entries. -/
theorem Matched.analytic_of_matrix (hq : HolAt q y)
    (hh : Horizontal (fun z ↦ (F z).fil) (q y))
    (hu : ∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i))
    (hi : LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))))
    {m t : ℕ} (g : Basis (Fin m) ((HolSheaf Y.ratPt) x) (B J.index x))
    (e : Basis (Fin t) ((HolSheaf Y.ratPt) x) (B (prev J.index) x))
    (s : Fin m → Cn n → V) (f : Fin t → V)
    (hs : ∀ j, IsSection (fun z ↦ (F z).fil) (q y) p (s j))
    (ω : Fin m → Fin t → ((Y.π.anHolMap cxPt).pullMod L) x)
    (hd : ∀ j, chartMap D x J.index (g j) = ∑ i, e i ⊗ₜ[(HolSheaf Y.ratPt) x] ω j i)
    (ht : ∀ v : Cn n, ∃ τ : ((Y.π.anHolMap cxPt).pullMod L) x →ₛₗ[fibreEval x] ℂ,
      ∀ j, ∑ i, τ (ω j i) • f i = (F (q y)).Q (p-1) (fderiv ℂ (s j) (q y) v))
    (hm : ∀ i, ∃ w ∈ localImage J.u x S, (F (q y)).Q p (u i (q y)) =
      ∑ j, fibreEval x (g.repr w j) • (F (q y)).Q p (s j (q y)))
    (he : ∀ᶠ z in 𝓝 y, G z = cols F p u (q z)) : J.AnalyticAtPoint M S r x G y := by
  let a := basisEval (fibreEval x) g (fun j => (F (q y)).Q p (s j (q y)))
  refine ⟨n,q,F,p,u,a,m,g,s,hq,hh,hu,hi,g.span_eq,hs,fun j => basisEval_basis _ _ _ j,?_,?_,he⟩
  · intro v
    obtain ⟨τ,hτ⟩ := ht v
    refine ⟨fibrePair (basisEval (fibreEval x) e f) τ, fun j => ?_⟩
    rw [← chartMap_eq,hd]
    simp only [map_sum, fibrePair_tmul, basisEval_basis]
    exact hτ j
  · intro i
    obtain ⟨w,hw,hw'⟩ := hm i
    exact Submodule.subset_span ⟨w,hw,hw'.symm⟩
end Matrix

#print axioms basisEval_basis
#print axioms Matched.analytic_of_matrix
#print axioms fibrePair_tmul
#print axioms fibrePair_sum
#print axioms chartMap_eq
#print axioms chartMap_succ
#print axioms Matched.analytic_of_fibre
end Positive.Active.Deng.BlockRead
end
