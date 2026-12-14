import Q476.GeomCurveRank
import Q476.GeomActiveBuild
import Q476.GeomActiveRelations
import Q476.GeomLocalGeneric

/-! The active part of an irreducible curve supplies a full component
of the inverse graph. Source and target may use different unit charts. -/

namespace Q476.GeomActiveComponent

open Algo MvPolynomial GeomActiveRelations GeomInverseCover
open scoped Q476.Algo.Zariski Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {L E : Type u} [Field L] [DecidableEq L] [IsAlgClosed L]
  [Field E] [Algebra L E] {d s : ℕ}
  {charts : List (Fin d → PolyExpr (Fin d) L)} {components : Fin s → DNF (Fin d) L}

set_option maxHeartbeats 1100000 in
theorem build (g : ProjectiveLoci charts components)
    (localVal : GeomLocalValuation.Condition g.surface) (hirr : IsIrreducible g.surface)
    (j₀ : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j₀ f)
    (gen : IntermediateField.adjoin L (Set.range f) = ⊤)
    (hE : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (a : E) (ha : a ≠ 0) (pull : ∀ j, aeval f (c j).toMv = a * φ (f j))
    (N Δ b : ℕ) (pos : 0 < Module.finrank (φ ^ N).fieldRange E)
    (bound : Module.finrank (φ ^ N).fieldRange E ≤ b ^ GeomReturnGraph.length d Δ)
    (I : Ideal (MvPolynomial (Fin d) L))
    (eq : ∀ x, x ∈ g.surface ↔ x.val ∈ zeroLocus L I)
    (F : MvPolynomial (Fin d) L) {m : ℕ} (hF : F.IsHomogeneous m)
    (upper : ∀ n : ℕ, (Module.finrank L
      (GeomPencilSpace.piece (I ⊔ Ideal.span {F}).radical n) : ℝ) ≤ Δ * (n : ℝ) + Δ)
    (J : Ideal (MvPolynomial (Fin d) L)) [J.IsPrime]
    (hg : J.IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (tr : Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ J) = 2)
    (C : Set (NormalPoint L d)) (eqC : ∀ x, x ∈ C ↔ x.val ∈ zeroLocus L J)
    (sub : C ⊆ g.surface) (closed : IsClosed C) (irr : IsIrreducible C)
    (proper : ∀ D : Set (NormalPoint L d), D ⊆ C → IsClosed D → D ≠ C → D.Finite)
    (active : (C ∩ locus g N {z | eval z.val F = 0}).Infinite) :
    ∃ G : GeomInverse.Component.{u,u,u} d Δ b L,
      ∀ z ∈ C ∩ locus g N {x | eval x.val F = 0},
        ∃ w, G.x w = z.val ∧ G.y w = ((definedValue charts)^[N] z).val := by
  let T := {z : NormalPoint L d | eval z.val F = 0}
  let Z := C ∩ locus g N T
  let y := (definedValue charts)^[N]
  have ht : IsClosed T := isClosed_homogeneous_zero hF
  obtain ⟨i,j,small,U,ho,⟨p,hp⟩,incl,units⟩ :=
    GeomActiveChart.exists_chart g N T C ht sub closed irr.2 proper active
  obtain ⟨V,hV,hpV,dom,n,P,hP,rep⟩ :=
    GeomIteratedAtlas.local_representation g N p (incl hp).2.1
  let W := U ∩ V
  let X := C ∩ W
  have openW : IsOpen W := ho.inter hV
  have xp : p ∈ X := ⟨hp.1,hp.2,hpV⟩
  have meet : X.Nonempty := ⟨p,xp⟩
  have left : X ⊆ C ∩ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  have right : X ⊆ V ∩ g.surface := fun _ hz => ⟨hz.2.2,sub hz.1⟩
  have inside : X ⊆ Z := left.trans incl
  have legal : Z ⊆ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) N :=
    fun _ hz => hz.2.1
  have targets (z) (hz : z ∈ X) : y z ∈ g.surface := last N z (legal (inside hz))
  have ux (z) (hz : z ∈ X) : z.val i = 1 ∧ (y z).val j = 1 := units z (left hz)
  let u := GeomGenericCone.f J i
  have hn := GeomGenericCone.x_ne_zero_on J C eqC i small
  have dim := GeomGenericCone.trdeg_one J hg tr i hn
  have gen' := GeomGenericCone.generates J i
  have restriction := restricted C irr.2 W openW meet i (fun z hz => (ux z hz).1) u
    (GeomGenericCone.source_on J C hg eqC i small)
  obtain ⟨v,hv,den,ev,rel⟩ := graph X meet y j (fun z hz => (ux z hz).2)
    P (fun z hz => rep z (right hz)) u restriction
  have surface_v : ∀ q ∈ I, aeval v q = 0 := fun q hq =>
    target X y u v rel q (fun z hz => (eq _).mp (targets z hz) _ hq)
  have cut_v : aeval v F = 0 := target X y u v rel F (fun z hz => (inside hz).2.2)
  have upper_v := GeomSecondBounds.finrank_pow_le_target I v surface_v F cut_v Δ upper
  obtain ⟨r,_,evalP⟩ := GeomLocalGeneric.generic g hirr j₀ least f source φ c hc a ha pull
    N V hV ⟨p,hpV,sub hp.1⟩ dom P hP rep
  have hf : GeomUnitGeneric.Homogeneous g.surface f :=
    fun q _ hq => GeomLocalGeneric.homo_iff g hirr j₀ least f source q hq
  have hf₀ : f j₀ = 1 := by
    have e := (source (MvPolynomial.X j₀ - 1)).mpr (fun z _ hz => by simp [hz])
    simpa only [map_sub, aeval_X, map_one, sub_eq_zero] using e
  have rank := GeomCurveRank.estimate g.surface localVal f hf j₀ hf₀ gen hE (φ ^ N) pos
    X (fun _ hz => sub hz.1) i j ⟨p,sub hp.1,(ux p xp).1.trans_ne one_ne_zero⟩
    ⟨y p,targets p xp,(ux p xp).2.trans_ne one_ne_zero⟩
    (fun _ hz => (ux _ hz).1) u v dim hv gen' restriction P hP r evalP den ev
  exact GeomActiveBuild.build g N Δ b Z X legal
    (GeomActiveChart.active_preirreducible g N T C ht sub closed irr.2 proper active)
    inside (dense C irr.2 W openW meet Z Set.inter_subset_left inside)
    i j ux u v (GeomGenericCone.unit J i hn) hv dim gen' rel upper_v
    (rank.imp_right fun h => ⟨h.1,h.2.trans bound⟩)

end Q476.GeomActiveComponent
