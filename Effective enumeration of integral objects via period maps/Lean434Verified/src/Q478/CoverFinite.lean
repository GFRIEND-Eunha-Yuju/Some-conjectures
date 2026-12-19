import Mathlib

/-! The group-theoretic step of choosing the cover. Pointwise separation
is an input here. Its construction from the coefficient ring is separate. -/

namespace Q478.Cover

universe u

structure FiniteImage (G : Type u) [Group G] where
  carrier : Type u
  [group : Group carrier]
  [finite : Finite carrier]
  map : G →* carrier
  onto : Function.Surjective map

attribute [instance] FiniteImage.group FiniteImage.finite

def ResiduallyFiniteByMaps (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ q : FiniteImage G, q.map x ≠ 1

variable {G : Type u} [Group G]

noncomputable def ofHom {H : Type u} [Group H] [Finite H] (f : G →* H) :
    FiniteImage G where
  carrier := f.range
  map := f.rangeRestrict
  onto := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩

theorem ofHom_ne_one {H : Type u} [Group H] [Finite H] (f : G →* H)
    {g : G} (h : f g ≠ 1) : (ofHom f).map g ≠ 1 := by
  change f.rangeRestrict g ≠ 1
  intro he
  exact h (congrArg (fun z : f.range => (z : H)) he)

theorem finiteImage_of_separates {F : Type u} [Group F] [Finite F]
    (f : G →* F) (s : Set G) (h : ∀ x ∈ s, x ≠ 1 → f x ≠ 1) :
    ∃ q : FiniteImage G, ∀ x ∈ s, x ≠ 1 → ∀ g : G, q.map (g * x * g⁻¹) ≠ 1 := by
  refine ⟨ofHom f, ?_⟩
  intro x hx hne g
  apply ofHom_ne_one
  intro he
  apply h x hx hne
  rw [map_mul, map_mul, map_inv] at he
  calc
    f x = (f g)⁻¹ * (f g * f x * (f g)⁻¹) * f g := by simp [mul_assoc]
    _ = 1 := by rw [he]; simp

theorem residuallyFiniteByMaps_of_separates
    (h : ∀ x : G, x ≠ 1 → ∃ (F : Type u) (_ : Group F) (_ : Finite F)
      (f : G →* F), f x ≠ 1) : ResiduallyFiniteByMaps G := by
  intro x hx
  obtain ⟨F, instG, instF, f, hf⟩ := h x hx
  exact ⟨ofHom f, ofHom_ne_one f hf⟩

theorem simultaneous_quotient (h : ResiduallyFiniteByMaps G)
    (s : Set G) (hs : s.Finite) :
    ∃ q : FiniteImage G, ∀ x ∈ s, x ≠ 1 → ∀ g : G, q.map (g * x * g⁻¹) ≠ 1 := by
  classical
  let t := {x : G | x ∈ s ∧ x ≠ 1}
  have ht : t.Finite := hs.subset (fun _ hx => hx.1)
  letI := ht.fintype
  have pointwise : ∀ i : t, ∃ q : FiniteImage G, q.map i.val ≠ 1 :=
    fun i => h i.val i.property.2
  let q := fun i : t => Classical.choose (pointwise i)
  letI : ∀ i : t, Fintype (q i).carrier := fun _ => Fintype.ofFinite _
  let f : G →* ((i : t) → (q i).carrier) :=
    { toFun := fun x i => (q i).map x
      map_one' := funext fun i => map_one (q i).map
      map_mul' := fun x y => funext fun i => map_mul (q i).map x y }
  apply finiteImage_of_separates f s
  intro x hx hne he
  let i : t := ⟨x, hx, hne⟩
  exact (Classical.choose_spec (pointwise i)) (congrFun he i)

end Q478.Cover
