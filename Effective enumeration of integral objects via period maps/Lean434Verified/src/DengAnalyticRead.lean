import DengArrowTransfer
import DengSatSingular

/-! # From the differential on analytic generators to the determinant test

At each good point it suffices to compute the derivatives on generators
of the analytic stalk. The complex column vectors need only be independent;
non-degeneracy of the Gram determinant follows from polarization. No algebraic
contraction or extension of the saturated image as a subbundle is used.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
namespace Positive.Active.Deng.BlockRead
open Higgs.Plucker Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open SatSingular
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n r : ℕ} {F : Cn n → Flag M} {z : Cn n} {p : ℤ}
    {u : Fin r → Cn n → V}

/-- This argument works for rank zero as well. Positivity is needed only
on the single graded piece containing the columns. -/
theorem gram_ne (h : LinearIndependent ℂ (fun i ↦ (F z).Q p (u i z))) :
    (cols F p u z).det ≠ 0 := by
  intro hz
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let w := ∑ i, x i • (F z).Q p (u i z)
  have hw : w ∈ (F z).grade p := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ((F z).Q_mem p _)
  have hn : w ≠ 0 := fun hw' ↦ hx (funext (Fintype.linearIndependent_iff.mp h x hw'))
  have he : star x ⬝ᵥ (cols F p u z).mulVec x = (sg p : ℂ) * M.h w w := by
    simp only [w, dotProduct, Matrix.mulVec, cols, Matrix.of_apply, Pi.star_apply,
      map_sum, map_smul, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, starRingEnd_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hz,dotProduct_zero] at he
  have hr := congrArg Complex.re he
  rw [Complex.zero_re,Complex.re_ofReal_mul] at hr
  exact ((F z).grade_pos hw hn).ne hr

section Generators
variable {R W U : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup U] [Module R U] {σ : R →+* ℂ} {a : W →ₛₗ[σ] V} {b : U →ₛₗ[σ] V}
    {d : W →ₗ[R] U} {ι : Type} {g : ι → W} {s : ι → Cn n → V}

/-- No derivative of a coefficient of a linear combination survives the
projection to the next grade. Work over the local ring, not its residue field. -/
theorem lowering_of_generators (hh : Horizontal (fun t ↦ (F t).fil) z)
    (hg : Submodule.span R (Set.range g) = ⊤)
    (hs : ∀ j, IsSection (fun t ↦ (F t).fil) z p (s j))
    (ha : ∀ j, a (g j) = (F z).Q p (s j z)) (v : Cn n)
    (hb : ∀ j, b (d (g j)) = (F z).Q (p-1) (fderiv ℂ (s j) z v)) (w : W) :
    lowering F z v (a w) = b (d w) := by
  have hw : w ∈ Submodule.span R (Set.range g) := hg.symm ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [ha,hb,lowering_section hh (hs j)]
  | zero => simp only [map_zero]
  | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
  | smul _ _ _ h => simp only [map_smulₛₗ,h,RingHom.id_apply]
end Generators

variable {Y : SchFT ℂ} {L E N : ModSh.{0,0,0} Y.X.𝒪} {l k : ℕ}
  {B : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)} {d : AnalyticMaps B L}
  {θ : E.Hom (N.tensor L)} (W : Matched B d k θ) {S : E.Sub}
  {T : Type} [TopologicalSpace T] [Plots T] {x : Y.ratPt} {y : T}
  {G : T → Matrix (Fin r) (Fin r) ℂ}

/-- Source generators are independent of the tangent direction. The
matrix and lifts live on the testing space (which may be a modification),
whereas the differential and its evaluation live on the original space. -/
def Matched.AnalyticAtPoint (M : Model V) (S : E.Sub) (r : ℕ) (x : Y.ratPt)
    (G : T → Matrix (Fin r) (Fin r) ℂ) (y : T) : Prop :=
  ∃ (n : ℕ) (q : T → Cn n) (F : Cn n → Flag M) (p : ℤ) (u : Fin r → Cn n → V)
    (a : B W.index x →ₛₗ[fibreEval x] V) (t : ℕ) (g : Fin t → B W.index x)
    (s : Fin t → Cn n → V),
    HolAt q y ∧ Horizontal (fun z ↦ (F z).fil) (q y) ∧
    (∀ i, IsSection (fun z ↦ (F z).fil) (q y) p (u i)) ∧
    LinearIndependent ℂ (fun i ↦ (F (q y)).Q p (u i (q y))) ∧
    Submodule.span ((HolSheaf Y.ratPt) x) (Set.range g) = ⊤ ∧
    (∀ j, IsSection (fun z ↦ (F z).fil) (q y) p (s j)) ∧
    (∀ j, a (g j) = (F (q y)).Q p (s j (q y))) ∧
    (∀ v, ∃ b : ((B (prev W.index)).tensor ((Y.π.anHolMap cxPt).pullMod L)) x →ₛₗ[fibreEval x] V, ∀ j,
      b (outgoing B d W.index x (g j)) = (F (q y)).Q (p-1) (fderiv ℂ (s j) (q y) v)) ∧
    (∀ i, (F (q y)).Q p (u i (q y)) ∈ Submodule.span ℂ
      (a '' (localImage W.u x S : Set (B W.index x)))) ∧
    ∀ᶠ z in 𝓝 y, G z = cols F p u (q z)

variable {W}
theorem Matched.AnalyticAtPoint.column (h : W.AnalyticAtPoint M S r x G y) :
    ColumnAt M θ S r x.val G y := by
  obtain ⟨n,q,F,p,u,a,t,g,s,hq,hh,hu,hi,hg,hs,ha,hb,hm,he⟩ := h
  refine ⟨n,q,F,p,u,read W.u x a,hq,hh,hu,gram_ne hi,?_,?_,he⟩
  · intro v
    obtain ⟨b,hb⟩ := hb v
    exact ⟨read (W.v.tensor ((Y.π.anHolMap cxPt).unitMod L)) x b,
      contract W.u _ x θ _ (W.comm x) a b _ (lowering_of_generators hh hg hs ha v hb)⟩
  · intro i
    rw [← read_span]
    exact hm i

variable {Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {ι : Type} {C : GramCover D A r ι}
    {ρ : Z.ratPt → Y.ratPt}
theorem Matched.interior (h : ∀ y : Z.ratPt, y.val.support ∉ D →
    ∃ i, y ∈ C.region i ∧ W.AnalyticAtPoint M S r (ρ y) (C.mat i) y) :
    C.Interior M θ S (fun y ↦ (ρ y).val) := by
  intro y hy
  obtain ⟨i,hi,hp⟩ := h y hy
  exact ⟨i,hi,hp.column⟩

#print axioms gram_ne
#print axioms lowering_of_generators
#print axioms Matched.AnalyticAtPoint.column
#print axioms Matched.interior
end Positive.Active.Deng.BlockRead
end
