import OAI.NumberTheory.Transcendence.Eff.PolyDiv
import Q474.Arithmetic.Content

/-! Effective scalar content and coefficientwise removal of the content. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective MonoidAlgebra
noncomputable section

variable {K Γ : Type*} [Field K] [CommGroup Γ]

open Classical in
def listContent (s : List (Polynomial K)) : Polynomial K :=
  s.foldr EuclideanDomain.gcd 0

theorem dvd_listContent_iff (s : List (Polynomial K)) (c : Polynomial K) :
    c ∣ listContent s ↔ ∀ p ∈ s, c ∣ p := by
  classical
  induction s with
  | nil => simp [listContent]
  | cons p s ih =>
    change c ∣ EuclideanDomain.gcd p (listContent s) ↔ _
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
      h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
      fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

theorem listContent_characterization (s : List (Polynomial K))
    (G : MonoidAlgebra (Polynomial K) Γ)
    (hs : ∀ p, p ∈ s ↔ ∃ γ ∈ G.coeff.support, p = G.coeff γ) (c : Polynomial K) :
    c ∣ listContent s ↔ single (1 : Γ) c ∣ G := by
  rw [dvd_listContent_iff, constant_dvd_iff]
  constructor
  · intro h γ
    by_cases hn : G.coeff γ = 0
    · rw [hn]
      exact dvd_zero _
    exact h _ ((hs _).mpr ⟨γ, Finsupp.mem_support_iff.mpr hn, rfl⟩)
  · intro h p hp
    obtain ⟨γ, _, rfl⟩ := (hs p).mp hp
    exact h γ

theorem listContent_coefficients (s : List (Polynomial K)) :
    (s.map (fun p => p / listContent s)).map (fun q => listContent s * q) = s := by
  classical
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id s)
  intro p hp
  change listContent s * (p / listContent s) = p
  have h := (dvd_listContent_iff s _).mp (dvd_refl _) p hp
  by_cases hn : listContent s = 0
  · rw [hn, zero_dvd_iff] at h
    rw [hn, zero_mul, h]
  exact EuclideanDomain.mul_div_cancel' hn h

theorem effective_listContent :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT s : List (Polynomial K), getE (listContent s)) := by
  classical
  eff_intro' K
  eff_list_induction p s ih
  · eff_change getE (0 : Polynomial K)
    eff
  · eff_change getE (EuclideanDomain.gcd p (listContent s))
    eff

theorem effective_remove_content :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT s : List (Polynomial K),
      getE (listContent s, s.map (fun p => p / listContent s))) := by
  eff_intro' K s
  eff_have : getE (listContent s)
  · eff_apply effective_listContent K s <;> eff
  eff

end
end Q474.Arithmetic
