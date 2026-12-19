import DengGraphQuotient
import DengGradeDet
import DengMultiMetric

/-! # From graph determinant frames to the actual graded Griffiths tensor

The graph basis of a filtration step need not be adapted. Its determinant
relative to an adapted basis is retained on both sides. This supplies the rescaling for a
nonzero tensor in the specified Hodge grade with precisely the transition
of the positive graph line, even for moving flags with repeated steps.
-/
noncomputable section
open Module PiTensorProduct
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorBlocks GriffithsPower
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {N : Model W} {Q B : Flag M} {R C : Flag N} {e : V ≃ₗ[ℂ] W}
    {p : ℤ} {d : ℤ → ℕ} {l : ℕ}

abbrev OrderAt (p : ℤ) (d : ℤ → ℕ) (l : ℕ) := (Fin l ⊕ Fin (d (p+1))) ≃ Fin (d p)

def adapted (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (Q.grade p)) :=
  splitBasis g (graphBasis hb (p+1) (finCongr (db (p+1))))

def ordering (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (Q.grade p)) : OrderAt p d l :=
  (graphOrder hb (adapted hb db g)).trans (finCongr (db p)).symm

def scaleAt (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (Q.grade p)) (o : OrderAt p d l) : ℂ :=
  frameFactor hb (adapted hb db g) (o.trans (finCongr (db p)))

theorem scaleAt_ne (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (Q.grade p)) (o : OrderAt p d l) : scaleAt hb db g o ≠ 0 :=
  frameFactor_ne _ _ _

theorem scaleAt_change (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (db : ∀ i, d i = stepRank B i)
    (dc : ∀ i, d i = stepRank C i) (g : Basis (Fin l) ℂ (Q.grade p))
    (g' : Basis (Fin l) ℂ (R.grade p)) (o : OrderAt p d l) :
    ((markedChange e h Q p).det / (markedChange e h Q (p+1)).det) * scaleAt hb db g o =
      scaleAt hc dc g' o * (LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap).det := by
  have ho : (o.trans (finCongr (db p))).trans (finCongr (h p)) = o.trans (finCongr (dc p)) := by
    ext i; rfl
  have hu : (finCongr (db (p+1))).trans (finCongr (h (p+1))) = finCongr (dc (p+1)) := by
    ext i; rfl
  have ha := det_marked_basis h he hb hc (adapted hb db g) (adapted hc dc g')
    (o.trans (finCongr (db p)))
  have hh := graph_det h he hb hc (p+1) (finCongr (db (p+1)))
  rw [hu] at hh
  rw [ho, adapted, adapted, det_step, hh] at ha
  rw [div_mul_eq_mul_div, div_eq_iff (markedChange_det_ne h he hb hc (p+1)), mul_assoc]
  exact ha

variable {s : Finset ℤ} {r : s → ℕ}

abbrev weight (s : Finset ℤ) (i : s) := i.val.toNat
abbrev Frames (Q : Flag M) (r : s → ℕ) := ∀ i : s, Basis (Fin (r i)) ℂ (Q.grade i.val)
abbrev Orders (d : ℤ → ℕ) (r : s → ℕ) := ∀ i : s, OrderAt i.val d (r i)

def scale (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) := ∏ i : s, scaleAt hb db (g i) (o i) ^ weight s i

theorem scale_ne (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) : scale hb db g o ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (scaleAt_ne _ _ _ _)

theorem scale_change (h : SameStepRanks B C) (he : Carries e Q R)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (db : ∀ i, d i = stepRank B i)
    (dc : ∀ i, d i = stepRank C i) (g : Frames Q r) (g' : Frames R r) (o : Orders d r) :
    (∏ i ∈ s, ((markedChange e h Q i).det / (markedChange e h Q (i+1)).det) ^ i.toNat) *
        scale hb db g o = scale hc dc g' o *
      ∏ i : s, (LinearMap.toMatrix (g i) (g' i) (gradeEquiv he i.val).toLinearMap).det ^ weight s i := by
  rw [← Finset.prod_coe_sort s (fun i ↦ ((markedChange e h Q i).det /
      (markedChange e h Q (i+1)).det) ^ i.toNat), scale, scale, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (mul_pow _ _ (weight s i)).symm.trans ((congrArg (· ^ weight s i)
    (scaleAt_change h he hb hc db dc (g i) (g' i) (o i))).trans (mul_pow _ _ _))

end Positive.Active.Deng.GradeDet
end
