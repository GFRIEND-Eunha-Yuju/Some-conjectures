import Q472Search.Executable
import Q472Search.Mixed
import Q472.Enumeration

namespace Q472.Dispatch
open Q472.Spectrum Q472.Univariate Q472.Arithmetic
open Q472Search

set_option maxHeartbeats 1400000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]

def support (s : Finset K) := (Enumeration.items ↥s).map Subtype.val

theorem support_nodup (s : Finset K) : (support s).Nodup := by
  apply List.Nodup.map Subtype.val_injective
  unfold Enumeration.items
  exact Finset.sort_nodup _ _

theorem support_eq (s : Finset K) : (support s).toFinset = s := by
  ext a
  rw [List.mem_toFinset, support, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.property
  · intro ha
    exact ⟨⟨a,ha⟩, Enumeration.mem_items _, rfl⟩

def height (F : Frame K) (n : ℕ) := Executable.envelope n F.n (Discriminant.bound F)

theorem height_spec (F : Frame K) (n : ℕ) : EffectiveLimit.Projective K n (height F n) := by
  rw [height, Executable.envelope_eq]
  exact Mixed.height_spec F n

def Exp (s : Finset K) : Prop := (s.erase 1).Nonempty

instance (s : Finset K) : Decidable (Exp s) := inferInstanceAs (Decidable (s.erase 1).Nonempty)

theorem small (s : Finset K) (h : ¬ Exp s) : s = ∅ ∨ s = {1} :=
  PolynomialCase.FromBranch.support_cases s fun a ha => by
    by_contra hn
    exact h ⟨a, Finset.mem_erase.mpr ⟨hn, ha⟩⟩

theorem active (s : Finset K) (h : Exp s) : ∃ i : ↥s, i.val ≠ 1 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨⟨a,(Finset.mem_erase.mp ha).2⟩,(Finset.mem_erase.mp ha).1⟩

variable {d : ℕ} (F : Frame K) (A B : Matrix (Fin d) (Fin d) ℤ) (x y : Fin d → ℤ)
    {M r k N s t : ℕ}
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (x l : K)) M r k)
    (E : Branch.Data (FieldData.operator (K := K) B) (fun l => (y l : K)) N s t)

def mixed (h : ¬ Exp D.s) : Bool :=
  if hd : D.s = {1} ∧ 1 ≤ D.d 1 then
    EffectiveBranches.solve F.n (height F) (EffectiveFrame.lower F)
      A B x y D E hd.1 hd.2 (support E.s)
  else
    EffectiveConstant.solve F.n (height F) (EffectiveFrame.lower F)
      A B x y D E (by
        rcases small D.s h with he | ho
        · exact Or.inl he
        · exact Or.inr ⟨ho, Nat.eq_zero_of_not_pos (fun hp => hd ⟨ho, hp⟩)⟩) (support E.s)

theorem mixed_iff (h : ¬ Exp D.s) (he : Exp E.s) (hs : Branch.Separated E.s) :
    mixed F A B x y D E h = true ↔
      ∃ n m : ℕ, (A ^ (M * (n+k)+r)).mulVec x = (B ^ (N * (m+t)+s)).mulVec y := by
  let σ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  rw [exists_comm]
  unfold mixed
  split
  · next hd =>
      obtain ⟨i,hi⟩ := active E.s he
      exact EffectiveBranches.solve_iff F.n (height F) (EffectiveFrame.lower F)
        σ F.degree.le (height_spec F) (EffectiveFrame.lower_spec F)
        A B x y D E hd.1 hd.2 _ (support_nodup E.s) (support_eq E.s) hs i hi
  · exact EffectiveConstant.solve_iff F.n (height F) (EffectiveFrame.lower F)
      σ F.degree.le (height_spec F) (EffectiveFrame.lower_spec F)
      A B x y D E _ _ (support_nodup E.s) (support_eq E.s)

end Q472.Dispatch

#print axioms Q472.Dispatch.mixed_iff
