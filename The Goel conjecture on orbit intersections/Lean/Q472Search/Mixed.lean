import Q472Search.Uniform
import Q472Search.Computable
import Q472.Arithmetic.Discriminant
import Q472.Univariate.EffectiveFrame
import Q472.Univariate.EffectiveBranches
import Q472.Univariate.EffectiveConstant

/-!
Specialize the univariate bounds to the actual field and the cardinality
of the table constructed from the input orbit. The projective bound is
computable in the recursion-theoretic sense. The executable search
accepts its evaluated integer values.
-/

namespace Q472Search.Mixed
open Q472.Arithmetic Q472.Spectrum Q472.Univariate

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] (F : Frame K)

noncomputable def height (t : ℕ) : ℕ := envelope t F.n (Discriminant.bound F)

theorem height_spec (t : ℕ) : EffectiveLimit.Projective K t (height F t) := by
  intro s hs v b hb
  have hcard : b.card ≤ t :=
    (Finset.card_le_univ b).trans (by simpa using hs)
  exact uniform_block F.degree.le (Discriminant.discr_le F) v b hcard hb

private theorem fixed_computable (f : ℕ × ℕ × ℕ → ℕ) (hf : Computable f)
    (d D : ℕ) : Computable (fun t => f (t,d,D)) := by
  have h : Computable (fun t : ℕ => (t,d,D)) :=
    Computable.id.pair (Computable.const (d,D))
  exact hf.comp h

theorem height_computable : Computable (height F) :=
  fixed_computable _ envelope_computable F.n (Discriminant.bound F)

variable {r : ℕ} (σ : K →+* ℂ)
    (A B : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ)
    {N a j M b k : ℕ}
    (L : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) N a j)
    (R : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) M b k)

include σ in
theorem solve_iff (hs : L.s = {1}) (hd : 1 ≤ L.d 1) (roots : List K)
    (hn : roots.Nodup) (he : roots.toFinset = R.s)
    (hsep : Branch.Separated R.s) (i : ↥R.s) (hi : i.val ≠ 1) :
    EffectiveBranches.solve F.n (height F) (EffectiveFrame.lower F)
      A B x y L R hs hd roots = true ↔
      ∃ m n : ℕ, (A ^ (N*(n+j)+a)).mulVec x = (B ^ (M*(m+k)+b)).mulVec y :=
  EffectiveBranches.solve_iff F.n (height F) (EffectiveFrame.lower F) σ F.degree.le
    (height_spec F) (EffectiveFrame.lower_spec F) A B x y L R hs hd roots hn he hsep i hi

include σ in
theorem constant_iff (hs : L.s = ∅ ∨ (L.s = {1} ∧ L.d 1 = 0))
    (roots : List K) (hn : roots.Nodup) (he : roots.toFinset = R.s) :
    EffectiveConstant.solve F.n (height F) (EffectiveFrame.lower F)
      A B x y L R hs roots = true ↔
      ∃ m n : ℕ, (A ^ (N*(n+j)+a)).mulVec x = (B ^ (M*(m+k)+b)).mulVec y :=
  EffectiveConstant.solve_iff F.n (height F) (EffectiveFrame.lower F) σ F.degree.le
    (height_spec F) (EffectiveFrame.lower_spec F) A B x y L R hs roots hn he

end Q472Search.Mixed

#print axioms Q472Search.Mixed.solve_iff
#print axioms Q472Search.Mixed.constant_iff
