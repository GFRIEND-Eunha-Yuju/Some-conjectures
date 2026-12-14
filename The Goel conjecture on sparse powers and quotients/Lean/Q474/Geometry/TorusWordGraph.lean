import Q474.Geometry.TorusWordCode

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry (Birat)

namespace Q474.Geometry
noncomputable section

variable {α K : Type} [Field K] [Fintype α]
    {X Y W : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {a : K} {E : List Poly}
    {e : EqPatch} {cut : Poly}

theorem torusGraphOpen.words [IsIntegral W] [IsIntegral X] [IsIntegral Y]
    (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) [IsClosedImmersion i]
    (s : List (MvPolynomial (Bool × α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K α) s)
    (q : W ⟶ X) [IsDominant q] (hq : Set.range q ⊆ P.U)
    (hπ : q ≫ π = i ≫ Sp.map singleZeroRingHom)
    (hf : f ≫ π = ρ) (hbir : Birat f) (he : e.Encodes a P)
    (h : GraphEqs P Q f a E) (hcut : (Q.outside a cut : Set Y).Nonempty)
    (w : Fin P.n → α → ℤ)
    (hw : ∀ j, (q.pt W.ptFn).eval (P.z j) =
      W.ptFn.eval (sectionCharacter (stratumUnits i) (w j)).val) :
    ∃ d, torusGraphOpen s a e.2 E cut Q.n (fun j => torusWord K (w j)) d := by
  obtain ⟨y, hy, hV⟩ := birat_generic_lift q hbir _ hcut
  have hb : π.pt (q.pt W.ptFn) = Sp.pt
      (i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))).spFn := by
    rw [← Scheme.pt.pt_comp, hπ, Scheme.Hom.pt_ptFn_sp]
  have hp : (q.pt W.ptFn).support ∈ P.U := by
    rw [Scheme.pt.support_pt]
    exact hq (Set.mem_range_self _)
  have hu : P.ev (q.pt W.ptFn) = fun j => i.spFn (torusPresentation K α (torusWord K (w j))) := by
    funext j
    have ht := torusWord_point i (w j) W.ptFn
    rw [i.pt_ptFn_sp, Sp.toRingHom_pt] at ht
    exact (hw j).trans ht.symm
  obtain ⟨d, hv⟩ := torus_graphTests_exists i s hi hf h cut
    (fun j => torusWord K (w j)) (q.pt W.ptFn) hb hp hu y hy hV
  exact ⟨d, torus_patch_test_generic i s hi he _ (q.pt W.ptFn) hb hp hu, hv⟩

theorem torusGraphOpen.word_orbit [CharZero K]
    (s : List (MvPolynomial (Bool × Option α) K))
    (hf : f ≫ π = ρ) (he : e.Encodes a P) (h : GraphEqs P Q f a E)
    (w : Fin P.n → Option α → ℤ) (d : MvPolynomial (Bool × Option α) K)
    (ht : torusGraphOpen s a e.2 E cut Q.n (fun j => torusWord K (w j)) d)
    (g : α → K) (hg : ∀ i, g i ≠ 0) :
    let z := fun m => torusEvaluation (orbitTuple g hg m)
    torusPresentation K (Option α) d ∉ nodeRadical (torusPresentation K (Option α)) s ∧
      ∀ m, 0 < m → nodeHit (torusPresentation K (Option α)) z s m →
        z m (torusPresentation K (Option α) d) ≠ 0 →
          ∃ y : Y.pt K, ρ.pt y = Sp.pt (RingHom.id K) ∧ y.support ∈ Q.outside a cut ∧
            (f.pt y).support ∈ P.U ∧ ∀ j, P.ev (f.pt y) j =
              ((m : K) ^ (w j none).toNat / (m : K) ^ (-w j none).toNat) *
                (∏ l, g l ^ w j (some l)) ^ m := by
  obtain ⟨hd, hl⟩ := torusGraphOpen.orbit s hf he h _ d ht g hg
  refine ⟨hd, ?_⟩
  intro m hm hhit hne
  obtain ⟨y, hy, hcut, hp, hv⟩ := hl m hhit hne
  exact ⟨y, hy, hcut, hp, fun j => (congrFun hv j).trans (torusWord_orbit g hg _ m hm)⟩

end
end Q474.Geometry
