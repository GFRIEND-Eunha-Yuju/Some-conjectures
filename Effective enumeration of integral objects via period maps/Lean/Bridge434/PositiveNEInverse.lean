import PositiveNormAction
import IntegralUnique
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false


theorem ne_comp_id {R U X Y W P : Scheme.{0}} (s t : R ⟶ U) [Etale t]
    (a : X ⟶ U) (π : X ⟶ W) [Mono (prod.lift π a)]
    (j : Y ⟶ X) [Mono j] (i : Y ⟶ P) [QuasiCompact i] [QuasiSeparated i]
    (p : P ⟶ X) [IsIntegralHom p]
    (hi : IntegralLLP i) (ip : i ≫ p = j)
    (h : pullback t (p ≫ a) ⟶ P) (v : pullback s (p ≫ a) ⟶ P)
    (l : pullback t (j ≫ a) ⟶ Y) (m : pullback s (j ≫ a) ⟶ Y)
    (hπ : h ≫ p ≫ π = pullback.snd t (p ≫ a) ≫ p ≫ π)
    (ha : h ≫ p ≫ a = pullback.fst t (p ≫ a) ≫ s)
    (vπ : v ≫ p ≫ π = pullback.snd s (p ≫ a) ≫ p ≫ π)
    (va : v ≫ p ≫ a = pullback.fst s (p ≫ a) ≫ t)
    (la : l ≫ j ≫ a = pullback.fst t (j ≫ a) ≫ s)
    (lh : actionPullbackMap t (p ≫ a) i
      (show i ≫ p ≫ a = j ≫ a by rw [← Category.assoc,ip]) ≫ h = l ≫ i)
    (mv : actionPullbackMap s (p ≫ a) i
      (show i ≫ p ≫ a = j ≫ a by rw [← Category.assoc,ip]) ≫ v = m ≫ i) :
    pullback.lift (pullback.fst t (p ≫ a)) h ha.symm ≫
      pullback.lift (pullback.fst s (p ≫ a)) v va.symm = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  rw [Category.assoc, pullback.lift_snd, Category.id_comp]
  let H := pullback.lift (pullback.fst t (p ≫ a)) h ha.symm
  let L := pullback.lift (pullback.fst t (j ≫ a)) l la.symm
  have ia : i ≫ p ≫ a = j ≫ a := by rw [← Category.assoc,ip]
  let k := actionPullbackMap t (p ≫ a) i ia
  have hk : IntegralLLP k :=
    hi.base_change (actionPullbackMap_square t (p ≫ a) i ia).flip
  have hp : (H ≫ v) ≫ p = pullback.snd t (p ≫ a) ≫ p := by
    apply (cancel_mono (prod.lift π a)).mp
    apply prod.hom_ext
    · unfold H
      simp only [Category.assoc, prod.lift_fst, vπ, pullback.lift_snd_assoc, hπ]
    · unfold H
      simp only [Category.assoc, prod.lift_snd, va, pullback.lift_fst_assoc,
        pullback.condition]
  have kh : k ≫ H = L ≫ actionPullbackMap s (p ≫ a) i ia := by
    unfold k H L
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,actionPullbackMap_fst,
        Category.assoc,actionPullbackMap_fst,pullback.lift_fst]
    · rw [Category.assoc,pullback.lift_snd,lh,Category.assoc,
        actionPullbackMap_snd,pullback.lift_snd_assoc]
  have e : k ≫ H ≫ v = (L ≫ m) ≫ i := by
    rw [← Category.assoc,kh,Category.assoc,mv,Category.assoc]
  have es : k ≫ pullback.snd t (p ≫ a) = pullback.snd t (j ≫ a) ≫ i :=
    actionPullbackMap_snd t (p ≫ a) i ia
  have em : L ≫ m = pullback.snd t (j ≫ a) := by
    apply (cancel_mono j).mp
    calc
      (L ≫ m) ≫ j = ((L ≫ m) ≫ i) ≫ p := by rw [Category.assoc (L ≫ m) i p,ip]
      _ = (k ≫ pullback.snd t (p ≫ a)) ≫ p := by
        rw [← e,Category.assoc,hp,Category.assoc]
      _ = pullback.snd t (j ≫ a) ≫ j := by rw [es,Category.assoc,ip]
  exact Bridge434.integral_unique hk (i := p) (by rw [e,es,em]) hp

#print axioms ne_comp_id
end
end Positive
