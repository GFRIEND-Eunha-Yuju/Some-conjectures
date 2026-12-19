import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Image

/-! Saturation on geometric points of an atlas. Scheme-theoretic descent
and the construction of arrow lifts for a particular atlas are separate. -/
namespace Q478.Desc

variable {U R V S : Type*} {src tgt : R → U} {s t : S → V}
  {A B : Set U}

def Saturated (src tgt : R → U) (A : Set U) : Prop :=
  src ⁻¹' A = tgt ⁻¹' A

theorem saturated_iff :
    Saturated src tgt A ↔ ∀ r, src r ∈ A ↔ tgt r ∈ A := by
  constructor
  · intro h r
    change r ∈ src ⁻¹' A ↔ r ∈ tgt ⁻¹' A
    exact Iff.of_eq (congrArg (fun T : Set R => r ∈ T) h)
  · intro h
    exact Set.ext h

theorem Saturated.arrow (h : Saturated src tgt A) (r : R) :
    src r ∈ A ↔ tgt r ∈ A := saturated_iff.mp h r

theorem Saturated.compl (h : Saturated src tgt A) :
    Saturated src tgt Aᶜ :=
  saturated_iff.mpr fun r => not_congr (h.arrow r)

theorem Saturated.inter (h : Saturated src tgt A) (k : Saturated src tgt B) :
    Saturated src tgt (A ∩ B) :=
  saturated_iff.mpr fun r => and_congr (h.arrow r) (k.arrow r)

theorem Saturated.union (h : Saturated src tgt A) (k : Saturated src tgt B) :
    Saturated src tgt (A ∪ B) :=
  saturated_iff.mpr fun r => or_congr (h.arrow r) (k.arrow r)

theorem Saturated.diff (h : Saturated src tgt A) (k : Saturated src tgt B) :
    Saturated src tgt (A \ B) :=
  h.inter k.compl

theorem saturated_iUnion {ι : Sort*} {F : ι → Set U} (h : ∀ i, Saturated src tgt (F i)) :
    Saturated src tgt (⋃ i, F i) := by
  apply saturated_iff.mpr
  intro r
  rw [Set.mem_iUnion, Set.mem_iUnion]
  exact exists_congr fun i => (h i).arrow r

theorem saturated_iInter {ι : Sort*} {F : ι → Set U} (h : ∀ i, Saturated src tgt (F i)) :
    Saturated src tgt (⋂ i, F i) := by
  apply saturated_iff.mpr
  intro r
  rw [Set.mem_iInter, Set.mem_iInter]
  exact forall_congr' fun i => (h i).arrow r

theorem Saturated.pullback (h : Saturated src tgt A) (f : V → U) (g : S → R)
    (hs : ∀ b, f (s b) = src (g b)) (ht : ∀ b, f (t b) = tgt (g b)) :
    Saturated s t (f ⁻¹' A) := by
  apply saturated_iff.mpr
  intro b
  change f (s b) ∈ A ↔ f (t b) ∈ A
  rw [hs, ht]
  exact h.arrow (g b)

theorem Saturated.image_of_lifts (h : Saturated src tgt A) (f : U → V)
    (hs : ∀ b x, f x = s b → ∃ r, src r = x ∧ f (tgt r) = t b)
    (ht : ∀ b x, f x = t b → ∃ r, tgt r = x ∧ f (src r) = s b) :
    Saturated s t (f '' A) := by
  apply saturated_iff.mpr
  intro b
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨r, hr, hf⟩ := hs b x he
    exact ⟨tgt r, (h.arrow r).mp (hr.symm ▸ hx), hf⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨r, hr, hf⟩ := ht b x he
    exact ⟨src r, (h.arrow r).mpr (hr.symm ▸ hx), hf⟩

theorem Saturated.image_of_source_lift (h : Saturated src tgt A) (f : U → V)
    (inv : ∀ b, ∃ c, s c = t b ∧ t c = s b)
    (lift : ∀ b x, f x = s b → ∃ r, src r = x ∧ f (tgt r) = t b) :
    Saturated s t (f '' A) := by
  have forward : ∀ b, s b ∈ f '' A → t b ∈ f '' A := by
    rintro b ⟨x, hx, he⟩
    obtain ⟨r, hr, hf⟩ := lift b x he
    exact ⟨tgt r, (h.arrow r).mp (hr.symm ▸ hx), hf⟩
  apply saturated_iff.mpr
  intro b
  refine ⟨forward b, ?_⟩
  obtain ⟨c, hc, hd⟩ := inv b
  rw [← hc, ← hd]
  exact forward c

end Q478.Desc
