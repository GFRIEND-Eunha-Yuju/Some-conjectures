import ZeroJoinCoord
import ZeroJoinReps

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech MvPolynomial
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

structure Chart {S : Scheme.{0}} (D : Atlas S) (U A B : Type)
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] (d w k : ℕ) where
  u : D.U ≅ Spec (CommRingCat.of U)
  r : D.R ≅ Spec (CommRingCat.of A)
  b : pullback D.t D.s ≅ Spec (CommRingCat.of B)
  target : pull r u D.t = algebraMap U A
  P : Algebra.Presentation U A (Fin d) (Fin w)
  l : Fin k → U
  generate : Subring.closure (Set.range l) = ⊤

variable {S : Scheme.{0}} {D : Atlas S} {U A B M : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [CommRing M]
  {d w k : ℕ} (T : Chart D U A B d w k)

def Chart.first := pull T.b T.r (pullback.fst D.t D.s)
def Chart.second := pull T.b T.r (pullback.snd D.t D.s)

def Chart.SourceRep (q : Fin k → MvPolynomial (Fin d) U) : Prop :=
  ∀ j, aeval T.P.val (q j) = pull T.r T.u D.s (T.l j)

def Chart.JoinRep (p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U) : Prop :=
  ∀ j, eval₂ (T.second.comp (algebraMap U A))
    (Sum.elim (T.first ∘ T.P.val) (T.second ∘ T.P.val)) (p j) =
      pull T.b T.r D.mul (T.P.val j)

theorem Chart.source_exists : ∃ q, T.SourceRep q :=
  Classical.axiomOfChoice fun j => source_rep T.P (pull T.r T.u D.s (T.l j))

theorem Chart.compat :
    T.first.comp (algebraMap U A) = T.second.comp (pull T.r T.u D.s) := by
  unfold Chart.first Chart.second
  rw [← T.target, ← pull_comp, ← pull_comp, pullback.condition]

theorem Chart.source_ext {f g : U →+* M} (h : ∀ i, f (T.l i) = g (T.l i)) : f = g := by
  have hh : Subring.closure (Set.range T.l) ≤ f.eqLocus g := by
    apply Subring.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  rw [T.generate] at hh
  exact RingHom.ext fun u => hh (show u ∈ (⊤ : Subring U) from trivial)

theorem Chart.arrow_ext {a b : Spec (CommRingCat.of M) ⟶ D.R}
    (ht : a ≫ D.t = b ≫ D.t)
    (h : ∀ i, coord T.r a (T.P.val i) = coord T.r b (T.P.val i)) : a = b := by
  have he := congrArg (coord T.u) ht
  rw [coord_comp T.r, coord_comp T.r, T.target] at he
  apply coord_inj T.r
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := T.P.aeval_val_surjective z
  change coord T.r a (eval₂Hom (algebraMap U A) T.P.val p) =
    coord T.r b (eval₂Hom (algebraMap U A) T.P.val p)
  rw [map_eval₂Hom, map_eval₂Hom, he, funext h]

end
end ZeroJoin
