import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.GroupAction.Defs

namespace Q478.Forms

variable {G : Type*} [Group G] {A : G → Type*}

/-- The product takes a pair of arrows to a_s ∘ s(a_t). -/
def ArrowCocycle (prodArrow : ∀ s t : G, A s → A t → A (s * t))
    (a : ∀ s, A s) : Prop :=
  ∀ s t, a (s * t) = prodArrow s t (a s) (a t)

section Search
variable [Fintype G] [DecidableEq G] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

def enumerateCocycles (prodArrow : ∀ s t : G, A s → A t → A (s * t)) :
    Finset (∀ s, A s) :=
  Finset.univ.filter fun a : ∀ s, A s =>
    ∀ s t, a (s * t) = prodArrow s t (a s) (a t)

@[simp] theorem mem_enumerateCocycles
    (prodArrow : ∀ s t : G, A s → A t → A (s * t)) (a : ∀ s, A s) :
    a ∈ enumerateCocycles prodArrow ↔ ArrowCocycle prodArrow a := by
  simp only [enumerateCocycles, Finset.mem_filter, Finset.mem_univ, true_and, ArrowCocycle]

end Search

/-- On atlas arrows the transport attached to c sends b to c ∘ s(b).
The geometric construction of the fibre and this compatibility are inputs. -/
@[instance_reducible] def twistedAtlasAction {B : Type*}
    (prodArrow : ∀ s t : G, A s → A t → A (s * t))
    (transport : ∀ s, A s → B ≃ B)
    (compatible : ∀ s t c d b,
      transport (s * t) (prodArrow s t c d) b = transport s c (transport t d b))
    (a : ∀ s, A s) (ha : ArrowCocycle prodArrow a) : MulAction G B where
  smul s b := transport s (a s) b
  one_smul b := by
    apply (transport 1 (a 1)).injective
    change transport 1 (a 1) (transport 1 (a 1) b) = transport 1 (a 1) b
    rw [← compatible, ← ha 1 1]
    exact congrArg (fun s : G => transport s (a s) b) (one_mul (1 : G))
  mul_smul s t b := by
    change transport (s * t) (a (s * t)) b = transport s (a s) (transport t (a t) b)
    rw [ha s t, compatible]

end Q478.Forms
