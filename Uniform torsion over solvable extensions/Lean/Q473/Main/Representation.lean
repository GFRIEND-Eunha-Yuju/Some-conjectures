import Q473.Main.Total
import Q473.PrimeBridge.Main
import Q473.DepthBridge.Primary

namespace Q473.Main
open Q473.Rank Q473.PrimeBridge Q473.DepthBridge
universe u v

/-- Finite quotient of the action on p-torsion, with coordinates. -/
structure ModRepresentation {Γ : Type u} [Group Γ] {X : Type v} [AddCommGroup X]
    (action : Γ → (X ≃+ X)) (g p : ℕ) where
  image : Type
  [group : Group image]
  [finite : Finite image]
  quotient : Γ →* image
  onto : Function.Surjective quotient
  matrices : image →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)
  coordinates : ↥(division X p) ≃+ (Fin (2*g) → ZMod p)
  commute : ∀ σ : Γ, ∀ x y : division X p, action σ x.val = y.val →
    (matrices (quotient σ)).mulVec (coordinates x) = coordinates y

attribute [instance] ModRepresentation.group ModRepresentation.finite

variable {g : ℕ} {T : Type} [Fintype T] {S : T → Type} [∀ t, Fintype (S t)]
variable (A : ∀ t, S t → Matrix (Fin (2*g)) (Fin (2*g)) ℤ)
variable (hsplit : ∀ t (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : S t → F),
  HasRepeatedBlocks (linComb (A t) y))

include hsplit in
theorem prime_bound_on_points (C : ℕ) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ] (X : Type v) [AddCommGroup X]
      (action : Γ → (X ≃+ X)) (m : ModRepresentation action g p),
      StableQuotients A C m.matrices →
      ∀ x : X, x ≠ 0 → p • x = 0 → ∀ h, fixedAt action h x → p ≤ B := by
  obtain ⟨B, hb⟩ := uniform_prime_bound A hsplit C
  refine ⟨B, ?_⟩
  intro p hp Γ _ X _ action m hq x hx hk h hfix
  let v : division X p := ⟨x, hk⟩
  have hv : m.coordinates v ≠ 0 := by
    intro hz
    have eq : v = 0 := m.coordinates.injective (hz.trans (map_zero m.coordinates).symm)
    exact hx (congrArg Subtype.val eq)
  apply hb p m.image m.matrices hq (m.coordinates v) hv h
  exact fixedAt_of_surjective action m.quotient m.onto h hfix (m.coordinates v)
    (fun a => (m.matrices a).mulVec) (fun σ hs => m.commute σ v v hs)

end Q473.Main
