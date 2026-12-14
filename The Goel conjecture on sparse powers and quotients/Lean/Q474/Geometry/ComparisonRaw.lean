import Q474.Geometry.ColumnTransfer
import Q474.Geometry.ComparisonColumns
import Q474.Geometry.LineTuple
import Q474.Geometry.FiveSlices
import Q474.Geometry.ErrorPresentation

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {R S V W τ μ ν : Type} {n a b c d : ℕ} {κ : Fin n → Type}

theorem numbered_generates {M : X.Line} {r : R → X.Raw} (h : M.Generates r)
    (e : Fin a ≃ R) : M.Generates (r ∘ e) := by
  refine ⟨fun i => h.reg _,?_⟩
  intro y
  obtain ⟨i,hi⟩ := h.exists_isUnit y
  exact ⟨e.symm i,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi⟩

def comparisonPositive (l : ℕ) (s : S → X.Raw) (u : τ → X.Raw) (v : μ → X.Raw)
    (z : X.Raw) (w : ν → X.Raw) (j : (S × τ) × (μ ⊕ ν)) : X.Raw :=
  s j.1.1 ^ l * u j.1.2 * Sum.elim v (fun b => z * w b) j.2

def comparisonNegative (l : ℕ) (r : R → X.Raw) (w : ν → X.Raw) (j : R × ν) : X.Raw :=
  r j.1 ^ l * w j.2

theorem marked_positive [IsIntegral X] {A M N : X.Line}
    (l : ℕ) (s : S → X.Raw) (u : τ → X.Raw) (v : μ → X.Raw) (z : X.Raw)
    (w : ν → X.Raw) (hs : A.Generates s) (hu : M.Generates u) (hw : N.Generates w)
    (hz : X.atGen z ≠ 0) :
    ∃ i, X.atGen (comparisonPositive l s u v z w i) ≠ 0 ∧
      ∀ (F : Type) [Field F] (x : X.pt F), x.eval (comparisonPositive l s u v z w i) ≠ 0 →
        x.eval z ≠ 0 := by
  obtain ⟨j,hj⟩ := hs.exists_isUnit (genericPoint X)
  obtain ⟨k,hk⟩ := hu.exists_isUnit (genericPoint X)
  obtain ⟨m,hm⟩ := hw.exists_isUnit (genericPoint X)
  refine ⟨((j,k),Sum.inr m),?_,?_⟩
  · simp only [comparisonPositive,Sum.elim_inr,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (show IsUnit (X.atGen (s j)) from hj).ne_zero)
      (show IsUnit (X.atGen (u k)) from hk).ne_zero)
      (mul_ne_zero hz (show IsUnit (X.atGen (w m)) from hm).ne_zero)
  · intro F _ x hx h
    exact hx (by simp [comparisonPositive,h])

set_option maxHeartbeats 1800000 in
theorem comparison_raw_test (l : ℕ) (r : R → X.Raw) (s : S → X.Raw)
    (u : τ → X.Raw) (v : μ → X.Raw) (z : X.Raw) (w : ν → X.Raw)
    (t : ∀ i, κ i → X.Raw) (pick : (∀ i, κ i) → τ)
    (hp : ∀ a, u (pick a) = ∏ i, t i (a i))
    {F : Type} [Field F] (x : X.pt F) (hz : x.eval z ≠ 0)
    (T : ∀ i, κ i → F) (hT : ∀ i, ∃ c : F, c ≠ 0 ∧ ∀ j, c * x.eval (t i j) = T i j) :
    columnTest l (fun i => x.eval (r i)) (fun i => x.eval (s i))
      (fun i => x.eval (comparisonPositive l s u v z w i))
      (fun i => x.eval (comparisonNegative l r w i)) T := by
  choose f hf he using hT
  have h (a : ∀ i, κ i) : (∏ i, f i) * x.eval (u (pick a)) = ∏ i, T i (a i) := by
    rw [hp,map_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he i _
  have hsum (i : μ ⊕ ν) : x.eval (Sum.elim v (fun b => z * w b) i) =
      Sum.elim (fun j => x.eval (v j)) (fun b => x.eval z * x.eval (w b)) i := by
    cases i <;> simp
  simp only [comparisonPositive,comparisonNegative,map_mul,map_pow,hsum]
  exact columnTest.build l (fun i => x.eval (r i)) (fun i => x.eval (s i))
    (fun i => x.eval (v i)) (fun i => x.eval (w i)) _ hz (fun i => x.eval (u i)) pick f hf h

set_option maxHeartbeats 2200000 in
theorem tuple_column_transfer (P : Patch π) (l : ℕ)
    (r : R → X.Raw) (s : S → X.Raw) (v : V → X.Raw) (w : W → X.Raw)
    (e : Fin a ≃ R) (f : Fin b ≃ S) (g : Fin c ≃ V) (h : Fin d ≃ W)
    {B : Fin a → MvPolynomial (Fin P.n) K} {C : Fin b → MvPolynomial (Fin P.n) K}
    {D : Fin c → MvPolynomial (Fin P.n) K} {E : Fin d → MvPolynomial (Fin P.n) K}
    (hB : PolynomialTuple P (r ∘ e) B) (hC : PolynomialTuple P (s ∘ f) C)
    (hD : PolynomialTuple P (v ∘ g) D) (hE : PolynomialTuple P (w ∘ h) E)
    {F : Type} [Field F] [Algebra K F] (x : X.pt F)
    (hx : π.pt x = Sp.pt (algebraMap K F)) (hx' : x.support ∈ P.U)
    (T : ∀ i, κ i → F)
    (test : columnTest l (fun i => x.eval (r i)) (fun i => x.eval (s i))
      (fun i => x.eval (v i)) (fun i => x.eval (w i)) T) :
    columnTest l (fun i => (B i).eval₂ (algebraMap K F) (P.ev x))
      (fun i => (C i).eval₂ (algebraMap K F) (P.ev x))
      (fun i => (D i).eval₂ (algebraMap K F) (P.ev x))
      (fun i => (E i).eval₂ (algebraMap K F) (P.ev x)) T := by
  obtain ⟨a,ha⟩ := hB x hx hx'
  obtain ⟨b,hb⟩ := hC x hx hx'
  obtain ⟨c,hc⟩ := hD x hx hx'
  obtain ⟨d,hd⟩ := hE x hx hx'
  exact test.transfer e f g h a b c d ha hb hc hd

end
end Q474.Geometry
