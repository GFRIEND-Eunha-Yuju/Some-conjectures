import Q473.ModelBridge.IsogenyFactors
import Q473.Variety.Divisibility
import Q473.Variety.Analytic

/-! A nonzero map from a divisible group of geometric points has a
nonzero projection in any given isogeny decomposition. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Q473.Variety Q473.ModelBridge Q473.DepthBridge
namespace Q473.Division

/-- A nonzero map between two simple abelian varieties is an isogeny
and hence admits a quasi-inverse. Here rational points detect maps
because the field is algebraically closed. See Stanford Mordell Seminar,
Lecture 2, Example 4.19 and Proposition 3.5(4). -/
def SimpleQuasiInverse (k : Type) [Field k] [IsAlgClosed k] : Prop :=
  ∀ (B C : AbelianVariety k), SimpleOverClosure B → SimpleOverClosure C →
    ∀ f : GroundMap B C, f.app (CMBasePoint k) ≠ 0 →
      ∃ (n : ℕ) (r : GroundMap C B), 0 < n ∧ r.comp f = GroundMap.times B n

variable {K : Type} [Field K] {A : AbelianVariety K}
    {B X : AbelianVariety (AlgebraicClosure K)}

theorem nonzero_projection (f : GroundMap B X) (hf : f.app (CMBasePoint _) ≠ 0)
    (s : IsogenyFactors A X) (hu : AnalyticUniformisation B) :
    ∃ (b : s.I) (i : Fin (s.count b)), ((s.proj b i).comp f).app (CMBasePoint _) ≠ 0 := by
  classical
  by_contra! h
  apply hf
  apply AddMonoidHom.ext
  intro x
  obtain ⟨ι,e,_⟩ := hu
  obtain ⟨y,hy⟩ := B.closedBase_divisible_of_uniformisation ι e s.n s.pos x
  let T := CMBasePoint (AlgebraicClosure K)
  have he := congrArg (fun u : GroundMap X X => u.app T (f.app T y)) s.sum
  change (∑ b, ∑ i, (s.inc b i).app T ((s.proj b i).app T (f.app T y))) =
    s.n • f.app T y at he
  change s.n • y = x at hy
  change f.app T x = 0
  rw [← hy, map_nsmul, ← he]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro i _
  have hz : (s.proj b i).app T (f.app T y) = 0 := DFunLike.congr_fun (h b i) y
  rw [hz, map_zero]

/-- Pull the quasi-inverse of a nonzero simple projection back to the
full target. The isogeny coordinates are those used for rational homology. -/
theorem split_from_projection (h : SimpleQuasiInverse (AlgebraicClosure K))
    (s : IsogenyFactors A X) (hu : AnalyticUniformisation B)
    (hB : SimpleOverClosure B) (f : GroundMap B X) (hf : f.app (CMBasePoint _) ≠ 0) :
    ∃ (n : ℕ) (r : GroundMap X B), 0 < n ∧
      ∀ x, r.app (CMBasePoint _) (f.app (CMBasePoint _) x) = n • x := by
  obtain ⟨b,i,hi⟩ := nonzero_projection f hf s hu
  obtain ⟨n,r,hn,hr⟩ := h B (s.X b).B hB (s.X b).simple ((s.proj b i).comp f) hi
  exact ⟨n, r.comp (s.proj b i), hn,
    fun x => congrArg (fun a : GroundMap B B => a.app (CMBasePoint _) x) hr⟩

end Q473.Division

