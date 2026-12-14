import Q474.PolynomialTuple
import Q474.Geometry.AssemblyEquations
import Q474.OrbitPresentation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open Q474.Decision Q474.Decision.FieldCode
namespace Q474
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {n m l : ℕ} {P : Patch π} {L M N : X.Line}

def orderedCodes (a : K) (d : ℕ)
    (b : Fin n → MvPolynomial (Fin l) K) (c : Fin m → MvPolynomial (Fin l) K)
    {u : ℕ} (w : Fin u → MvPolynomial (Fin l) K) (h v : HeightCode) : Prop :=
  ∃ pr ps pu pv : List Poly,
    pr.map (fun q => q.val a l) = List.ofFn b ∧
    ps.map (fun q => q.val a l) = List.ofFn c ∧
    pu.map (fun q => q.val a l) = List.ofFn (fun i => b i ^ d) ∧
    pv.map (fun q => q.val a l) = List.ofFn (fun i : Fin (m*u) =>
      c (finProdFinEquiv.symm i).1 ^ d * w (finProdFinEquiv.symm i).2) ∧
    h = (Recipe.literal [] pr,Recipe.literal [] ps) ∧
    v = (Recipe.literal [] pu,Recipe.literal [] pv)

theorem orderedCodes_exists (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (d : ℕ) (b : Fin n → MvPolynomial (Fin l) K) (c : Fin m → MvPolynomial (Fin l) K)
    {u : ℕ} (w : Fin u → MvPolynomial (Fin l) K) :
    ∃ h v, orderedCodes a d b c w h v := by
  obtain ⟨pr,hpr⟩ := Geometry.list_poly_exists ha hr (List.ofFn b)
  obtain ⟨ps,hps⟩ := Geometry.list_poly_exists ha hr (List.ofFn c)
  obtain ⟨pu,hpu⟩ := Geometry.list_poly_exists ha hr (List.ofFn (fun i => b i ^ d))
  obtain ⟨pv,hpv⟩ := Geometry.list_poly_exists ha hr (List.ofFn (fun i : Fin (m*u) =>
      c (finProdFinEquiv.symm i).1 ^ d * w (finProdFinEquiv.symm i).2))
  exact ⟨_,_,pr,ps,pu,pv,hpr,hps,hpu,hpv,rfl,rfl⟩

theorem orderedCodes.sound {A B : X.Modules} (ha : Represents L A) (d : ℕ)
    (hb : Represents (L^d / N) B) (a : K)
    (r : Fin n → X.Raw) (s : Fin m → X.Raw) (t : Fin l → X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) (ht : N.Generates t)
    {b : Fin n → MvPolynomial (Fin P.n) K} {c : Fin m → MvPolynomial (Fin P.n) K}
    {w : Fin l → MvPolynomial (Fin P.n) K}
    (hpr : PolynomialTuple P r b) (hps : PolynomialTuple P s c) (hpt : PolynomialTuple P t w)
    (h v : HeightCode) (hc : orderedCodes a d b c w h v) :
    ∃ (H : Presentation A) (G : Presentation B),
      H.Realizes (𝟙 X) P a h ∧ G.Realizes (𝟙 X) P a v ∧
      ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
        G.height x = (d : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)) := by
  obtain ⟨pr,ps,pu,pv,er,es,eu,ev,rfl,rfl⟩ := hc
  exact ordered_adapted_error P a ha d hb r s t hr hs ht pr ps pu pv
    (hpr.encode a pr er) (hps.encode a ps es) (PolynomialTuple.encode (hpr.pow d) a pu eu)
    (PolynomialTuple.encode (PolynomialTuple.tensor (hps.pow d) hpt) a pv ev)

end Q474
