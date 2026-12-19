import Mathlib.Data.List.Nodup
import Q478.FormsOrbit
import Q478.FormsPlaces

namespace Q478.Forms

variable {A B : Type*} {V G : Type} {F : A → Type} {W : ∀ a, F a → Type} [DecidableEq V]

/-- A candidate is an arrow family. The output records its descended class. -/
def integralForms (R : A → A → Prop) [DecidableRel R] (xs : List A)
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a) : List B :=
  ((orbitReps R xs).filter fun a => (atlas a).test S (chosen a)).map descend

private theorem distinctImages (R : A → A → Prop) (f : A → B)
    (reflect : ∀ a b, f a = f b → R a b) (p : A → Bool)
    (xs : List A) (h : xs.Pairwise (fun a b => ¬ R a b)) :
    ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    cases hp : p a with
    | false => simpa [hp] using ih ht
    | true =>
      rw [List.filter_cons, if_pos hp, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hmem
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact ha b (List.mem_filter.mp hb).1 (reflect a b he.symm)

theorem integralForms_nodup (R : A → A → Prop) [DecidableRel R] (xs : List A)
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a)
    (reflect : ∀ a b, descend a = descend b → R a b) :
    (integralForms R xs descend atlas S chosen).Nodup :=
  distinctImages R descend reflect _ _ (orbitReps_pairwise R xs)

/-- The geometric inputs are splitting, effective descent on isomorphism
classes and the local extension criterion on the original base. -/
theorem mem_integralForms_iff (R : A → A → Prop) [DecidableRel R]
    (hR : Equivalence R) (xs : List A)
    (descend : A → B) (atlas : ∀ a, PlaceData V (F a) (W a) G)
    (S : List V) (chosen : ∀ a, F a) (Integral : B → Prop)
    (split : ∀ y, Integral y → ∃ a ∈ xs, descend a = y)
    (invariant : ∀ a b, R a b → descend a = descend b)
    (extend : ∀ a ∈ xs, Integral (descend a) ↔ (atlas a).localCriterion S)
    (y : B) : y ∈ integralForms R xs descend atlas S chosen ↔ Integral y := by
  unfold integralForms
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    obtain ⟨ha', ht⟩ := List.mem_filter.mp ha
    exact (extend a (orbitReps_subset R xs ha')).mpr
      (((atlas a).test_iff S (chosen a)).mp ht)
  · intro hy
    obtain ⟨a, ha, rfl⟩ := split y hy
    obtain ⟨b, ⟨hb, hab⟩, _⟩ := orbitReps_unique R hR xs ha
    have he := invariant a b hab
    refine List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, he.symm⟩
    apply ((atlas b).test_iff S (chosen b)).mpr
    apply (extend b (orbitReps_subset R xs hb)).mp
    rw [← he]
    exact hy

end Q478.Forms

