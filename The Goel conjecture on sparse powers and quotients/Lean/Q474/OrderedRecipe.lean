import Q474.OrderedPresentation
import OAI.NumberTheory.EffectiveVojta.Recipe.Composition

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474
variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K}
  (f : Y ⟶ X) (p : Patch π) (a : K)

def TupleLaws {n : ℕ} (r : Fin n → Y.Raw) (ps : List Poly) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (y : Y.pt F),
    π.pt (f.pt y) = Sp.pt (algebraMap K F) → (f.pt y).support ∈ p.U →
      ∃ u : Fˣ, ps.map (Poly.eval · (algebraMap K F a) (p.coord (f.pt y))) =
        List.ofFn (fun i => u.val * y.eval (r i))

theorem tuple_laws_realize {n : ℕ} {r : Fin n → Y.Raw} {ps : List Poly}
    (h : TupleLaws f p a r ps) (G : Generator Y)
    (hv : ∀ (F : Type) [Field F] (y : Y.pt F) (u : Fˣ),
      List.ofFn (fun i => u.val * y.eval (r i)) ∈ G.valueLists y) :
    G.Realizes f p a (Recipe.literal [] ps) := by
  intro F _ _ y he hp
  obtain ⟨u,hu⟩ := h y he hp
  refine ⟨⟨_,Recipe.mem_eval_literal.mpr ⟨by simp,rfl⟩⟩,?_⟩
  intro zs hz
  rw [(Recipe.mem_eval_literal.mp hz).2,hu]
  exact hv F y u

theorem ordered_recipe {n m : ℕ} {L M : Y.Line} {A : Y.Modules} (rep : Represents L A)
    (r : Fin n → Y.Raw) (s : Fin m → Y.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) (ps qs : List Poly)
    (hp : TupleLaws f p a r ps) (hq : TupleLaws f p a s qs) :
    ∃ H : Presentation A, H.Realizes f p a (Recipe.literal [] ps,Recipe.literal [] qs) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Y.pt F),
        H.height y = projectiveHeight (fun i => y.eval (r i)) -
          projectiveHeight (fun j => y.eval (s j)) := by
  obtain ⟨P,Q,e,hv,hh⟩ := ordered_presentation rep r s hr hs
  exact ⟨⟨P,Q,e⟩,⟨tuple_laws_realize f p a hp P (fun F _ y u => (hv F y u 1).1),
    tuple_laws_realize f p a hq Q (fun F _ y v => (hv F y 1 v).2)⟩,hh⟩

end Q474
