import Q474.Geometry.VolumeControl
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry logCotangent
namespace Q474.Geometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000 in
theorem volume_identity {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    {K : Type} [Field K] [CharZero K] {π : X ⟶ Sp K} {D : Set X} {n : ℕ}
    (h : SNCN π D n) (f : Fin n → X.Raw)
    (hf : ∀ i, X.RegOn Dᶜ (f i)) (hu : ∀ i y, y ∉ D → IsUnit (f i y))
    (s : X.Raw)
    (hs : ∀ (x : X) (a b : Fin n → MonoidAt D x),
        (∀ j, X.toFn x (α D x (a j)) ≠ 0) →
        (∀ j, X.toFn x (α D x (b j)) ≠ 0) →
        (∀ j, X.atGen (f j) = X.toFn x (α D x (a j)) / X.toFn x (α D x (b j))) →
        s x = h.logCot.volume x
          (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j))) :
    h.volume (genericPoint X) (fun i => f i (genericPoint X)) =
      (∏ i, f i (genericPoint X)) * s (genericPoint X) := by
  let x := genericPoint X
  have hx : x ∉ D := generic_off h.snc.nc.isClosed h.snc.nc.isCartier
  obtain ⟨a,b,hb,hn,eq⟩ := exists_boundary_ratios h x f hf hu
  have ha : ∀ i, X.toFn x (α D x (a i)) ≠ 0 := by
    intro i hz
    exact hn i ((eq i).trans (by rw [hz,zero_div]))
  have he (i : Fin n) : α D x (a i) = f i x * α D x (b i) := by
    apply X.toFn_injective x
    rw [map_mul, (hf i x hx).toFn]
    exact ((eq_div_iff (hb i)).mp (eq i)).symm
  rw [hs x a b ha hb eq]
  refine Eq.trans (congrArg (h.logCot.volume x) (funext fun i =>
    dx_local_ratio π (a i) (b i) (f i x) (monoid_unit_interior hx _) (he i))) ?_
  exact (h.logCot.volume x).map_smul_univ (fun i => f i x)
    (fun i => logCotangent.dlog π D x (a i) - logCotangent.dlog π D x (b i))

end Q474.Geometry
