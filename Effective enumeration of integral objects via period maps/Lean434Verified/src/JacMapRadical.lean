import Mathlib.RingTheory.Ideal.Maps

namespace Bridge434.Jac

variable {R S : Type*} [CommRing R] [CommRing S]
  (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
  (hker : RingHom.ker f ≤ I)

include hf hker in
theorem map_radical :
    Ideal.map f I.radical = (Ideal.map f I).radical :=
  Ideal.map_radical_of_surjective hf hker

theorem map_list_span (l : List R) :
    Ideal.span {y | y ∈ l.map f} = Ideal.map f (Ideal.span {x | x ∈ l}) := by
  rw [Ideal.map_span]
  congr 1
  ext y
  exact List.mem_map

include hf hker in
theorem map_radical_list (J : Ideal R) (hJ : J = I.radical) (l : List R)
    (hl : Ideal.span {x | x ∈ l} = J) :
    Ideal.span {y | y ∈ l.map f} = (Ideal.map f I).radical := by
  rw [map_list_span, hl, hJ, map_radical f hf I hker]

end Bridge434.Jac
