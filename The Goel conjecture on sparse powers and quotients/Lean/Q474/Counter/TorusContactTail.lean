import Q474.Counter.TorusAtlas
import Q474.Arithmetic.ExpansionGraph
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
open scoped Classical NumberField
namespace Q474.Counter
open ProjectiveTest AGFrame Solvers
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {n k : ℕ} {X Y : SchFT K} {A D : Set Y.X}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

def torusContactTail (e : K ≃+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l d C B : ℕ)
    (j : T ⟶ X.X) (q : Y ⟶ X)
    (first : Homogeneous Y.π A) (second : Homogeneous Y.π D) : Prop :=
  ∀ m : ℕ, B < m → ∃ x : Y.X.pt L,
      q.hom.pt x = j.pt ((torusOrbit g hg m).map e.toRingHom) ∧
      (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
        (torusOrbit g hg m).toRingHom (single u.val 1))) ≤
          (l : ℝ) * Contact.count (π := Y.π) (D := A) (Sum.inr first) x +
            Contact.count (π := Y.π) (D := D) (Sum.inr second) x +
            ((l : ℝ) + 1) * (normalizedLogDiscriminant L + (1 / (d : ℝ)) *
              projectiveHeight (fun i : Option (Option α) =>
                i.elim 1 (fun u => (torusOrbit g hg m).toRingHom
                  (single (Pi.basisFun ℤ (Option α) u) 1)))) + C

set_option maxHeartbeats 2500000 in
theorem patchGraphTail_of_contact_data (e : K ≃+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l d P C B : ℕ)
    (r : (Bool × Option α) ≃ Fin k) (j : T ⟶ X.X)
    (hj : j ≫ X.π = Sp.map singleZeroRingHom) (q : Y ⟶ X)
    (first : Homogeneous Y.π A) (second : Homogeneous Y.π D)
    (data : ∃ (us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K))
          (vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)),
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q first.embedding i (us i)) ∧
        (∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q second.embedding i (vs i)) ∧
        PatchBound P us first.equations 1 ∧
        PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i))))
    (hz : ∀ m : ℕ, B < m → ∀ i, torusEvaluation (orbitTuple g hg m) (p i) ≠ 0)
    (h : torusContactTail e g hg p l d C B j q first second) :
    PatchGraphTail e g hg p l d P C B := by
  obtain ⟨us,vs,hu,hv,hb,hc⟩ := data
  exact patchGraphTail_of_torus e g hg p l d P C B r j hj q first second hu hv hb hc hz h

set_option synthInstance.maxSize 3500
set_option maxHeartbeats 4500000 in
theorem effective_torus_contact_tail :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (n : ℕ)
        (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (k m : ℕ),
      ALL (r : (Bool × Option ι) ≃ Fin k) (b : Option (Option ι) ≃ Fin m),
      getE (fun i => r i) ⟶ₑ getE (fun i => r.symm i) ⟶ₑ getE (fun i => b.symm i) ⟶ₑ
      INPUT (q : Y ⟶ target (orbitShape b) (base (Sp K)))
        (s : Shape) (g : Y ⟶ target s (base (Sp K)))
        (qs : List (MvPolynomial (Fin s.n) K))
        (t : Shape) (h : Y ⟶ target t (base (Sp K)))
        (rs : List (MvPolynomial (Fin t.n) K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (j : Sp (AddMonoidAlgebra K (Option ι → ℤ)) ⟶ (target (orbitShape b) (base (Sp K))).X)
        (hj : j ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom)
        (_ : PSpace.HasCoords (j ≫ prod.snd) (fun i : Option (Option ι) =>
          i.elim 1 (fun a => (stratumUnits (𝟙 (Sp (AddMonoidAlgebra K (Option ι → ℤ)))) a).val)))
        (hg : IsClosedImmersion g.hom) (hh : IsClosedImmersion h.hom)
        (A D : Set Y.X) (hA : (shapeEmbedding g hg).CutsOut A qs)
        (hD : (shapeEmbedding h hh).CutsOut D rs)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∉ A)
        (_ : ∀ (F : Type) [Field F] (z : (Sp (AddMonoidAlgebra K (Option ι → ℤ))).pt F)
          (y : Y.X.pt F), q.hom.pt y = j.pt z → y.support ∈ D → ∃ i, z.toRingHom (p i) = 0),
      FIND P : ℕ, 0 < P ∧
        ∀ (L : Type) [Field L] [NumberField L] (e : K ≃+* L) (w : ι → K)
          (hw : ∀ i, w i ≠ 0) (l d C B : ℕ),
        (∀ m : ℕ, B < m → ∀ i, torusEvaluation (orbitTuple w hw m) (p i) ≠ 0) →
        torusContactTail e w hw p l d C B j q
          (Homogeneous.mk ∅ (shapeEmbedding g hg) qs hA)
          (Homogeneous.mk ∅ (shapeEmbedding h hh) rs hD) →
        PatchGraphTail e w hw p l d P C B) := by
  eff_intro' ι K Y a rel n p k m r b q s g qs t h rs hgen ha hr j hj hc hg hh A D hA hD hu hv
  eff_obtain P hP := effective_torus_fiber_pair ι K Y a rel n p k m r b q s g qs t h rs
    hgen ha hr j hj hc hg hh A D hA hD hu hv
  all_goals try eff
  eff_use P
  · eff
  refine ⟨hP.1,?_⟩
  intro L _ _ e w hw l d C B hz htail
  exact patchGraphTail_of_contact_data e w hw p l d P C B r j hj q
    (Homogeneous.mk ∅ (shapeEmbedding g hg) qs hA)
    (Homogeneous.mk ∅ (shapeEmbedding h hh) rs hD) hP.2 hz htail

theorem torusContactTail.mono {e : K ≃+* L} {g : α → K} {hg : ∀ i, g i ≠ 0}
    {p : Fin n → AddMonoidAlgebra K (Option α → ℤ)} {l d C B B' : ℕ}
    {j : T ⟶ X.X} {q : Y ⟶ X}
    {first : Homogeneous Y.π A} {second : Homogeneous Y.π D}
    (h : torusContactTail e g hg p l d C B j q first second) (hle : B ≤ B') :
    torusContactTail e g hg p l d C B' j q first second :=
  fun m hm => h m (lt_of_le_of_lt hle hm)

set_option maxHeartbeats 2400000 in
theorem effective_torus_factor_cut (hnz : EffectiveTorusNonzero) :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option ι → ℤ)) (B : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
        (_ : ∀ i, p i ≠ 0),
      FIND B' : ℕ, B ≤ B' ∧ ∀ m : ℕ, B' < m → ∀ i,
        torusEvaluation (orbitTuple g hg m) (p i) ≠ 0) := by
  unfold EffectiveTorusNonzero at hnz
  eff_intro' ι K a rel g n p B hgen ha hr hg hind hp
  have hprod : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  eff_obtain N hN := hnz ι K a rel g (∏ i, p i) hgen ha hr hg hind hprod
  all_goals try eff
  eff_use max B N
  · eff
  refine ⟨le_max_left _ _,?_⟩
  intro m hm i
  have h := hN m (lt_of_le_of_lt (le_max_right _ _) hm)
  rw [map_prod] at h
  exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)

end
end Q474.Counter
