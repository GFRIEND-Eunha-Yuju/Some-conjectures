import Q474.Geometry.QuotientCut

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
    {X Y : Scheme.{0}} {π : X ⟶ Sp K}

def wordTest {n : ℕ} (s : List (MvPolynomial (Bool × Option α) K))
    (a : K) (u E : List Poly) (cut : Poly) (r : ℕ)
    (w : Fin n → Option α → ℤ) (j : Fin n) (d : MvPolynomial (Bool × Option α) K) : Prop :=
  (∃ l, w j (some l) ≠ 0) ∧ torusGraphOpen s a u E cut r (fun t => torusWord K (w t)) d

theorem semi_wordTest :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × Option α) K)) (a : K) (u E : List Poly)
        (cut : Poly) (r n : ℕ) (w : Fin n → Option α → ℤ) (j : Fin n)
        (d : MvPolynomial (Bool × Option α) K), semi (wordTest s a u E cut r w j d)) := by
  eff_intro' α K s a u E cut r n w j d
  unfold wordTest
  eff_apply can_semi_and
  · eff_apply can_semi_exists
    · eff
    eff_intro l
    eff
  eff_intro _
  eff_apply semi_torus_graph_open (Option α) K s n r a u E cut _ d
  all_goals eff [effective_torusWord]

theorem wordTest.of_graph {n : ℕ} {s : List (MvPolynomial (Bool × Option α) K)}
    {a : K} {u E : List Poly} {cut : Poly} {r : ℕ}
    {w : Fin n → Option α → ℤ} {j : Fin n} {d : MvPolynomial (Bool × Option α) K}
    (g : α → K) (h : Function.Injective (fun m : ℕ => (∏ l, g l ^ w j (some l)) ^ m))
    (ht : torusGraphOpen s a u E cut r (fun t => torusWord K (w t)) d) :
    wordTest s a u E cut r w j d := by
  refine ⟨?_, ht⟩
  by_contra! he
  exact Nat.zero_ne_one (h (show (∏ l, g l ^ w j (some l)) ^ (0 : ℕ) = (∏ l, g l ^ w j (some l)) ^ (1 : ℕ) by simp [he]))

set_option maxHeartbeats 1400000 in
theorem wordTest.bound {a : K} {rel : List Rational.Code}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ t : α → ℤ, t ≠ 0 → Function.Injective (fun m : ℕ => (∏ l, g l ^ t l) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (b : ProjectiveEmbedding π) (k j : Fin b.n) (p : Y ⟶ X) (T : X.Opens)
    (hT : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))
    {ρ : Y ⟶ Sp K} (hp : p ≫ π = ρ) (u : EqPatch) (Q : Patch ρ) (E : List Poly) (cut : Poly)
    (hu : u.Encodes a (b.patch k)) (hE : GraphEqs (b.patch k) Q p a E)
    (w : Fin b.n → Option α → ℤ) (d : MvPolynomial (Bool × Option α) K)
    (ht : wordTest s a u.2 E cut Q.n w j d)
    (D W C : ℕ)
    (upper : ∀ m : ℕ, 0 < m → ∀ y : Y.pt K, ρ.pt y = Sp.pt (RingHom.id K) →
      y.support ∈ Q.outside a cut → (p.pt y).support ∈ T → (p.pt y).support ∈ (b.patch k).U →
      (∀ l, (b.patch k).ev (p.pt y) l =
        ((m : K) ^ (w l none).toNat / (m : K) ^ (-w l none).toNat) *
          (∏ i, g i ^ w l (some i)) ^ m) →
      projectiveHeight (fun i => (b.j.pt (p.pt y)).eval (PSpace.X i)) ≤
        (D : ℝ) * (Real.log m + W + C)) :
    let z := fun m => torusEvaluation (orbitTuple g hg m)
    torusPresentation K (Option α) d ∉ nodeRadical (torusPresentation K (Option α)) s ∧
      ∀ m, nodeHit (torusPresentation K (Option α)) z s m →
        z m (torusPresentation K (Option α) d) ≠ 0 →
        m ≤ quotientCut rel (w j none) D W C := by
  obtain ⟨⟨l, hl⟩, hv⟩ := ht
  obtain ⟨hd, hy⟩ := torusGraphOpen.word_orbit s hp hu hE w d hv g hg
  refine ⟨hd, ?_⟩
  intro m hm hne
  by_cases hpos : 0 < m
  · obtain ⟨y, hπ, hc, hx, hw⟩ := hy m hpos hm hne
    have hopen := quotient_orbit_open b T hT k g hg w m hpos _ hx hw
    have hinj := hind (fun t => w j (some t)) (fun he => hl (congrFun he l))
    exact quotientCut_correct hgen ha hr b _ k j hx _ hinj _ D W C m hpos (hw j)
      (upper m hpos y hπ hc hopen hx hw)
  · omega

end
end Q474.Geometry

