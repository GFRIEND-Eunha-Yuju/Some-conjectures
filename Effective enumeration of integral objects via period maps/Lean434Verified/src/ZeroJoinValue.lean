import ZeroJoinChart
import ZeroJoinPullback
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech MvPolynomial
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {U A B M : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [CommRing M]
  {d w k : ℕ} (T : Chart D U A B d w k)

theorem Chart.join_exists : ∃ p, T.JoinRep p := by
  have hgen : Subring.closure (Set.range T.first ∪ Set.range T.second) = ⊤ :=
    closure_projections D T.u T.r T.b
  exact Classical.axiomOfChoice fun j => join_rep T.P (pull T.r T.u D.s) T.first T.second T.compat
    (fun x => by rw [hgen]; trivial) (pull T.b T.r D.mul (T.P.val j))

theorem Chart.source_value {q : Fin k → MvPolynomial (Fin d) U} (hq : T.SourceRep q)
    (a : Spec (CommRingCat.of M) ⟶ D.R) (j : Fin k) :
    coord T.u (a ≫ D.s) (T.l j) =
      eval₂ (coord T.u (a ≫ D.t)) (coord T.r a ∘ T.P.val) (q j) := by
  rw [coord_comp T.r T.u a D.s, RingHom.comp_apply, ← hq j]
  change coord T.r a (eval₂Hom (algebraMap U A) T.P.val (q j)) = _
  rw [map_eval₂Hom, coord_comp T.r T.u a D.t, T.target]
  rfl

theorem Chart.join_value {p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U} (hp : T.JoinRep p)
    (a b : Spec (CommRingCat.of M) ⟶ D.R) (h : a ≫ D.t = b ≫ D.s) (j : Fin d) :
    coord T.r (D.join a b h) (T.P.val j) =
      eval₂ (coord T.u (b ≫ D.t))
        (Sum.elim (coord T.r a ∘ T.P.val) (coord T.r b ∘ T.P.val)) (p j) := by
  let z := pullback.lift a b h
  have hf : (coord T.b z).comp T.first = coord T.r a := by
    unfold Chart.first
    rw [← coord_comp]
    simp [z]
  have hg : (coord T.b z).comp T.second = coord T.r b := by
    unfold Chart.second
    rw [← coord_comp]
    simp [z]
  change coord T.r (z ≫ D.mul) _ = _
  rw [coord_comp T.b T.r, RingHom.comp_apply, ← hp j]
  change coord T.b z (eval₂Hom _ _ (p j)) = _
  rw [map_eval₂Hom, ← RingHom.comp_assoc, hg, coord_comp T.r T.u, T.target]
  have he : (fun i => coord T.b z (Sum.elim (T.first ∘ T.P.val) (T.second ∘ T.P.val) i)) =
      Sum.elim (coord T.r a ∘ T.P.val) (coord T.r b ∘ T.P.val) := by
    funext i
    cases i with
    | inl i => exact DFunLike.congr_fun hf (T.P.val i)
    | inr i => exact DFunLike.congr_fun hg (T.P.val i)
  rw [he]
  rfl
end
end ZeroJoin

