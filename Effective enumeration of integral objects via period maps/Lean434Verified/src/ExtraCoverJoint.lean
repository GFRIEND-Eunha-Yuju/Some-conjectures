import Q478.CoverTransport

namespace Q478.Cover

universe u

variable {P G Q : Type*} [Group P] [Group G] [Group Q]

/-- A sheet in the orbit of x, with its witness kept in Prop. -/
def sheetOrbit (f : P →* Q) (x : Q) : Set Q :=
  Set.range (fun p => f p * x)

/-- Each restricted orbit is a copy of the same quotient group,
realized as the image. The inverse is right translation by x⁻¹. -/
def orbitEquiv (f : P →* Q) (x : Q) : f.range ≃ sheetOrbit f x where
  toFun y := ⟨y.val * x, by
    obtain ⟨p, hp⟩ := y.property
    exact ⟨p, congrArg (fun z => z * x) hp⟩⟩
  invFun z := ⟨z.val * x⁻¹, by
    obtain ⟨p, hp⟩ := z.property
    change f p * x = z.val at hp
    refine ⟨p, ?_⟩
    rw [← hp, mul_inv_cancel_right]⟩
  left_inv y := Subtype.ext (mul_inv_cancel_right y.val x)
  right_inv z := Subtype.ext (inv_mul_cancel_right z.val x)

theorem orbitEquiv_action (f : P →* Q) (x : Q) (p : P) (y : f.range) :
    (orbitEquiv f x (f.rangeRestrict p * y)).val =
      f p * (orbitEquiv f x y).val :=
  mul_assoc (f p) y.val x

/-- Chains are oriented from the base point to the object. Closing a
composite cancels the intermediate chain, including for mixed path and
arrow steps. -/
theorem closed_transport_cocycle (q : G →* Q) (a b c g h : G) (x : Q) :
    transportPerm q (c⁻¹ * (h * g) * a) x =
      transportPerm q (c⁻¹ * h * b) (transportPerm q (b⁻¹ * g * a) x) := by
  rw [← transport_comp]
  simp [mul_assoc]

/-- Relabelling by the difference of two chains is natural on every arrow. -/
theorem closed_transport_change (q : G →* Q) (a b a' b' g : G) (x : Q) :
    transportPerm q (b'⁻¹ * g * a') (transportPerm q (a'⁻¹ * a) x) =
      transportPerm q (b'⁻¹ * b) (transportPerm q (b⁻¹ * g * a) x) := by
  rw [← transport_comp, ← transport_comp]
  simp [mul_assoc]

/-- A single quotient for the atlas. On every restricted orbit, return
of two lifted paths to the same endpoint is detected by the same kernel,
and the orbit is equivariantly parametrized by the restricted image. -/
theorem transport_cover_orbits {C I A : Type*} {J : I → Type*} {K n : Type u}
    [Field K] [Fintype n] [DecidableEq n] [Fintype C]
    [Finite I] [∀ i, Finite (J i)] [Finite A]
    (localGen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    (k : C → ℕ) (m : ℕ)
    (T : (c : C) → Fin (k c) → transportSubgroup localGen arrow)
    (ρ : P →* transportSubgroup localGen arrow) :
    ∃ q : FiniteImage (transportSubgroup localGen arrow),
      (∀ c (a : Fin (k c) → Fin m), boundaryWord (T c) a ≠ 1 →
        ∀ g : transportSubgroup localGen arrow, ∀ x : q.carrier,
          q.map (g * boundaryWord (T c) a * g⁻¹) * x ≠ x) ∧
      (∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker) ∧
      (∀ (x : q.carrier) (p r : P), q.map (ρ p) * x = q.map (ρ r) * x ↔
        r⁻¹ * p ∈ (q.map.comp ρ).ker) ∧
      (∀ x : q.carrier, ∃ e : (q.map.comp ρ).range ≃ sheetOrbit (q.map.comp ρ) x,
        ∀ p y, (e ((q.map.comp ρ).rangeRestrict p * y)).val =
          q.map (ρ p) * (e y).val) := by
  obtain ⟨q, avoid, stab⟩ := transport_boundary_cover localGen arrow k m T ρ
  refine ⟨q, avoid, stab, ?_, fun x =>
    ⟨orbitEquiv (q.map.comp ρ) x, orbitEquiv_action (q.map.comp ρ) x⟩⟩
  intro x p r
  change (q.map.comp ρ) p * x = (q.map.comp ρ) r * x ↔
    (q.map.comp ρ) (r⁻¹ * p) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact ⟨fun h => (mul_right_cancel h).symm, fun h => congrArg (fun y => y * x) h.symm⟩

end Q478.Cover

