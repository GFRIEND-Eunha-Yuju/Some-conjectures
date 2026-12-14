import Q474.Geometry.PrimeOrbitCases
import Q474.Geometry.QuotientPatch
import Q474.Geometry.ProjectedUnits
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra TopologicalSpace
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section

variable {K α : Type} [Field K] [NumberField K] [Fintype α]

/- All auxiliary strata and the basis of the saturated lattice have
disappeared from the graph certificate. The finite data retained at the
target are a patch index, one expanding coordinate and integral weights. -/
set_option maxHeartbeats 3000000 in
theorem prime_orbit_graph (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (hn : nodeRadical (torusPresentation K (Option α)) s ≠ ⊥)
    (hp : (nodeRadical (torusPresentation K (Option α)) s).IsPrime) :
    (∃ d b, timeTest s d b) ∨
    ∃ (X Y : Scheme.{0}) (π : X ⟶ Sp K) (p : Y ⟶ X) (T : X.Opens)
      (b : ProjectiveEmbedding π) (k j : Fin b.n) (w : Fin b.n → Option α → ℤ),
      IsIntegral X ∧ IsProjective π ∧ Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧
      Big (logCanonical (p ≫ π) (p ⁻¹' (T : Set X)ᶜ)) ∧
      (∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x)) ∧ w k = 0 ∧
      Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m) ∧
      ∀ (a : K) (u : EqPatch) {ρ : Y ⟶ Sp K} (Q : Patch ρ) (E : List Poly) (cut : Poly),
        p ≫ π = ρ → u.Encodes a (b.patch k) → GraphEqs (b.patch k) Q p a E →
        (Q.outside a cut : Set Y).Nonempty →
        ∃ d, torusGraphOpen s a u.2 E cut Q.n (fun l => torusWord K (w l)) d := by
  classical
  rcases prime_orbit_cases g hg hind s hn hp with h | ⟨W,hW,i,hc,_,hk,_,r,e,j,hj,_⟩
  · exact Or.inl h
  have : IsNoetherianRing (AddMonoidAlgebra K (Option α → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing K _
  have : NoetherianSpace W := i.isEmbedding.isInducing.noetherianSpace
  let ρ := i ≫ Sp.map (singleZeroRingHom (R := K) (M := Option α → ℤ))
  obtain ⟨X,Y,π,q,p,T,φ,hX,hπ,hφ,hq,hcoords,hT,hbase,_,hr,hp',hb,_⟩ :=
    stratum_model_data ρ (stratumUnits i) (stratumUnits_regular i) e
  have := hr.integral
  let b := (Fintype.equivFin (Option (Fin r))).symm
  let B := quotientEmbedding π φ hφ b
  let w := quotientWeights e b
  refine Or.inr ⟨X,Y,π,p,T,B,b.symm none,b.symm (some j),w,hX,hπ,hr,hp',hb,?_,?_,?_,?_⟩
  · intro x
    change x ∈ T ↔ ∀ t, IsUnit (φ.rawMap (PSpace.X (b t)) x)
    rw [hT x]
    exact ⟨fun h t => h (b t), fun h t => by simpa using h (b.symm t)⟩
  · simp [w, quotientWeights]
  · simpa [w, quotientWeights] using hj
  intro a u ρ Q E cut hρ hu hE hcut
  refine torusGraphOpen.words i s hk q
    (quotientPatch_range q (stratumUnits i) e b hφ hcoords) hbase hρ hr.birat hu hE hcut w ?_
  intro l
  exact congrFun (quotientPatch_coordinates q (stratumUnits i) e b hφ hcoords W.ptFn).2 l

end
end Q474.Geometry



