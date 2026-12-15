import PositiveBoundaryDepth

open Q478.Cover
namespace Positive
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem free_projection (H : Type) [CommGroup H] [Group.FG H] :
    ∃ (D : Type) (_ : Fintype D) (φ : H →* (D → Multiplicative ℤ)), Finite φ.ker := by
  obtain ⟨ι, D, hι, hD, p, hp, e, ⟨E⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  letI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let φ := (MonoidHom.fst _ _).comp E.toMonoidHom
  refine ⟨D, hD, φ, Finite.of_injective (fun x : φ.ker => (E x.val).2) ?_⟩
  intro x y h
  apply Subtype.ext
  apply E.injective
  exact Prod.ext ((show (E x.val).1 = 1 from x.property).trans
    (show (E y.val).1 = 1 from y.property).symm) h

theorem chart_free_projection {G : Type} [Group G] {k : ℕ} (T : Fin k → G)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (D : Type) (_ : Fintype D)
      (φ : Subgroup.closure (Set.range T) →* (D → Multiplicative ℤ)), Finite φ.ker := by
  let H := Subgroup.closure (Set.range T)
  have hcomm : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hc i j)
  letI : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun x y => Subtype.ext
      ((Subgroup.le_centralizer_iff_isMulCommutative.mpr hcomm) y.property x.val x.property) }
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
    ((Subgroup.fg_iff H).mpr ⟨Set.range T, rfl, Set.finite_range T⟩)
  exact free_projection H

theorem transport_torsion_free {C I A : Type} {J : I → Type} {K n : Type}
    [Field K] [Fintype n] [DecidableEq n] [Finite C]
    [Finite I] [∀ i, Finite (J i)] [Finite A]
    (localGen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    {k : C → ℕ} (T : (c : C) → Fin (k c) → transportSubgroup localGen arrow)
    (hc : ∀ c i j, Commute (T c i) (T c j)) :
    ∃ (D : C → Type) (_ : ∀ c, Fintype (D c))
      (φ : ∀ c, Subgroup.closure (Set.range (T c)) →* (D c → Multiplicative ℤ))
      (q : FiniteImage (transportSubgroup localGen arrow)),
      ∀ c (z : Subgroup.closure (Set.range (T c))) (g : transportSubgroup localGen arrow)
        (x : q.carrier), q.map (g * z.val * g⁻¹) * x = x →
        (z = 1 ↔ ∀ i, (φ c z i).toAdd = 0) := by
  classical
  choose D hD φ hφ using fun c => chart_free_projection (T c) (hc c)
  let L := Σ c, (φ c).ker
  letI : Fintype L := Fintype.ofFinite _
  let a : L → transportSubgroup localGen arrow := fun l => l.2.val.val
  obtain ⟨q,hq⟩ := transport_depth localGen arrow (k := fun _ : L => 1)
    (fun l _ => a l) 2
  refine ⟨D,hD,φ,q,?_⟩
  intro c z g x hx
  constructor
  · rintro rfl i
    rw [map_one]
    rfl
  · intro hz
    have hk : z ∈ (φ c).ker := show φ c z = 1 from funext fun i =>
      (Multiplicative.toAdd.injective (hz i))
    let l : L := ⟨c,z,hk⟩
    have hw : boundaryWord (fun _ : Fin 1 => a l) (fun _ => (1 : Fin 2)) = z.val := by
      simp [boundaryWord, List.ofFn_succ, a, l]
    by_contra hn
    have hne : z.val ≠ 1 := fun h => hn (Subtype.ext h)
    have havoid := hq l (fun _ => 1)
    change boundaryWord (fun _ : Fin 1 => a l) (fun _ => (1 : Fin 2)) ≠ 1 →
      ∀ g, ∀ x : q.carrier, q.map (g *
        boundaryWord (fun _ : Fin 1 => a l) (fun _ => (1 : Fin 2)) * g⁻¹) * x ≠ x at havoid
    rw [hw] at havoid
    exact havoid hne g x hx

#print axioms transport_torsion_free
end
end Positive
