import Q478.HodgeHiggs

namespace Q478.Hodge.HodgeGrading

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable (D : HodgeGrading K E) {H : Set (E →ₗ[K] E)}

/-- The projections are supplied by the direct sum decomposition at one point. -/
theorem projection_mem
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)
    (proj : ℤ → E →ₗ[K] E)
    (onPiece : ∀ i p x, x ∈ D.piece p → proj i x = if i = p then x else 0)
    (i : ℤ) : proj i ∈ centralizer H := by
  intro h hh
  apply D.ext_on_pieces
  intro p x hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, onPiece i p _ (preserves h hh p x hx),
    onPiece i p x hx]
  by_cases hip : i = p <;> simp [hip]

theorem comp_mem_centralizer {S T : E →ₗ[K] E}
    (hS : S ∈ centralizer H) (hT : T ∈ centralizer H) :
    S.comp T ∈ centralizer H := by
  intro h hh
  rw [LinearMap.comp_assoc, hT h hh, ← LinearMap.comp_assoc, hS h hh,
    LinearMap.comp_assoc]

theorem block_mem
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)
    (proj : ℤ → E →ₗ[K] E)
    (onPiece : ∀ i p x, x ∈ D.piece p → proj i x = if i = p then x else 0)
    {T : E →ₗ[K] E} (hT : T ∈ centralizer H) (i j : ℤ) :
    (proj i).comp (T.comp (proj j)) ∈ centralizer H :=
  comp_mem_centralizer (D.projection_mem preserves proj onPiece i)
    (comp_mem_centralizer hT (D.projection_mem preserves proj onPiece j))

theorem sum_blocks_mem
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)
    (proj : ℤ → E →ₗ[K] E)
    (onPiece : ∀ i p x, x ∈ D.piece p → proj i x = if i = p then x else 0)
    {T : E →ₗ[K] E} (hT : T ∈ centralizer H) (s : Finset (ℤ × ℤ)) :
    (∑ ij ∈ s, (proj ij.1).comp (T.comp (proj ij.2))) ∈ centralizer H := by
  intro h hh
  induction s using Finset.induction_on with
  | empty => simp
  | @insert ij s hne ih =>
    rw [Finset.sum_insert hne, LinearMap.add_comp, LinearMap.comp_add, ih,
      D.block_mem preserves proj onPiece hT ij.1 ij.2 h hh]

end Q478.Hodge.HodgeGrading
