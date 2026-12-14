import Q474.Counter.OrbitFactor
import Q474.Counter.ProductSupport
import Q474.Counter.UnitSupport

/-! Label a point of a product support by its first summand in a decomposition.
A shortest chord between different labels exposes a binomial, while ensuring
that the initial form of the first factor has at least two terms. -/

namespace Q474.Counter

variable {K A : Type*} [Field K] [AddCommGroup A]
  [NoZeroDivisors (AddMonoidAlgebra K A)]

private theorem label_max {F p q : AddMonoidAlgebra K A}
    (hp : p ≠ 0) (hq : q ≠ 0) (hF : F = p * q)
    {label : A → A}
    (hl : ∀ x ∈ F.coeff.support, label x ∈ p.coeff.support ∧
      ∃ b ∈ q.coeff.support, x = label x + b)
    (w : A →+ ℤ) {x : A} (hx : x ∈ F.coeff.support)
    (hmax : w x = weightIndex w F) : w (label x) = weightIndex w p := by
  obtain ⟨ha, b, hb, he⟩ := hl x hx
  have ha' := le_weightIndex w p _ ha
  have hb' := le_weightIndex w q _ hb
  have hw : w x = w (label x) + w b := (congrArg w he).trans (map_add w _ _)
  rw [hF, weightIndex_mul w hp hq] at hmax
  omega

private theorem label_varies {F p q : AddMonoidAlgebra K A}
    (hp : p ≠ 0) (hq : q ≠ 0) (hF : F = p * q) (hn : ¬ IsUnit p)
    {ι : Type*} (coord : ι → A →+ ℤ)
    (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    {label : A → A}
    (hl : ∀ x ∈ F.coeff.support, label x ∈ p.coeff.support ∧
      ∃ b ∈ q.coeff.support, x = label x + b) :
    ∃ x ∈ F.coeff.support, ∃ y ∈ F.coeff.support, label x ≠ label y := by
  by_contra hs
  have heq (x : A) (hx : x ∈ F.coeff.support) (y : A) (hy : y ∈ F.coeff.support) :
      label x = label y := by
    by_contra h
    exact hs ⟨x, hx, y, hy, h⟩
  have hne : F ≠ 0 := by rw [hF]; exact mul_ne_zero hp hq
  apply hn
  apply isUnit_of_support_subsingleton hp
  intro a ha b hb
  by_contra hab
  obtain ⟨i, hi⟩ := sep a b hab
  obtain ⟨x, hx, hxm⟩ := weightIndex_attained (coord i) hne
  obtain ⟨y, hy, hym⟩ := weightIndex_attained (-(coord i)) hne
  have htop := label_max hp hq hF hl (coord i) hx hxm
  have hbot := label_max hp hq hF hl (-(coord i)) hy hym
  rw [← heq x hx y hy, AddMonoidHom.neg_apply] at hbot
  have ha₁ := le_weightIndex (coord i) p a ha
  have hb₁ := le_weightIndex (coord i) p b hb
  have ha₂ := le_weightIndex (-(coord i)) p a ha
  have hb₂ := le_weightIndex (-(coord i)) p b hb
  rw [AddMonoidHom.neg_apply] at ha₂ hb₂
  omega

/-- Any nonzero Laurent polynomial supported on a finite transitive orbit
is squarefree over any field of characteristic zero. -/
theorem orbit_squarefree [CharZero K] (G : Type*) [Group G] [Fintype G]
    [DistribMulAction G A] {ι : Type*} [Fintype ι]
    (coord : ι → A →+ ℤ) (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (F : AddMonoidAlgebra K A) (hF : F ≠ 0)
    (trans : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, ∃ g : G, g • x = y) :
    Squarefree F := by
  classical
  intro p hdiv
  by_contra hn
  obtain ⟨q, hprod⟩ := hdiv
  have he : F = p * (p * q) := hprod.trans (mul_assoc p p q)
  have hp : p ≠ 0 := by intro h; apply hF; rw [he, h, zero_mul]
  have hq : p * q ≠ 0 := by intro h; apply hF; rw [he, h, mul_zero]
  have dec (x : A) (hx : x ∈ F.coeff.support) :
      ∃ a ∈ p.coeff.support, ∃ b ∈ (p * q).coeff.support, x = a + b :=
    support_decompose p (p * q) (by rwa [← he])
  let label : A → A := fun x =>
    if hx : x ∈ F.coeff.support then Classical.choose (dec x hx) else 0
  have hl : ∀ x ∈ F.coeff.support, label x ∈ p.coeff.support ∧
      ∃ b ∈ (p * q).coeff.support, x = label x + b := by
    intro x hx
    simp only [label, dif_pos hx]
    exact Classical.choose_spec (dec x hx)
  have hdiff := label_varies hp hq he hn coord sep hl
  obtain ⟨w, x, y, hx, hy, hxy, hlabels, hw, hmax⟩ :=
    orbit_exposed_pair_distinct_labels G coord F.coeff.support
      (fun a _ b _ => sep a b) trans label hdiff
  have htop : w x = weightIndex w F := by
    refine le_antisymm (le_weightIndex w F x hx) ?_
    obtain ⟨z, hz, hzt⟩ := weightIndex_attained w hF
    rw [← hzt]
    by_cases hzx : z = x
    · exact le_of_eq (congrArg w hzx)
    by_cases hzy : z = y
    · exact le_of_eq ((congrArg w hzy).trans hw.symm)
    exact (hmax z hz hzx hzy).le
  have h₁ := mem_weightInitial w (hl x hx).1 (label_max hp hq he hl w hx htop)
  have h₂ := mem_weightInitial w (hl y hy).1 (label_max hp hq he hl w hy (hw.symm.trans htop))
  obtain ⟨i, hi⟩ := sep x y hxy
  have hs : Squarefree (weightInitial w F) := by
    rw [weightInitial_exposed_pair F w hx hy hxy hw hmax]
    exact binomial_squarefree (coord i) hi (Finsupp.mem_support_iff.mp hx)
      (Finsupp.mem_support_iff.mp hy)
  have hu : IsUnit (weightInitial w p) := by
    apply hs
    exact ⟨weightInitial w q, by rw [hprod, map_mul, map_mul]⟩
  exact hlabels (unit_support_subsingleton coord sep hu h₁ h₂)

end Q474.Counter
