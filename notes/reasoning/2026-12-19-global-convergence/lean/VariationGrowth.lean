import VariationRise
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

theorem increase (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (q : Model k E R (region m E R)) {u : Bundle}
    (hu : u.1 ∈ S) (ne : sensitive u.2)
    (tr : ∀ t, (q.liftFlow t u).2 (C-U) = 0) :
    0 < gauge k u.2 ∧ gauge k u.2 < gauge k (q.liftFlow 1 u).2 := by
  have pos (t) := positive hk hm he hr h.1 _ (q.physical hm h hu t).1
  have zero (v) (e : ∀ s, (q.liftFlow s u).2 v = 0) (t) :
      action k m E R (q.liftFlow t u) v = 0 := by
    have d := q.lift_deriv hm h (u := q.liftFlow t u) (q.physical hm h hu t).1
    have a := vanishes (k := k) (m := m) (E := E) (R := R)
      (y := fun s => q.liftFlow s (q.liftFlow t u)) v
      (fun s => by rw [← q.lift_add]; exact e _) (by rw [q.lift_zero]; exact d)
    rwa [q.lift_zero] at a
  have zu (t) : (q.liftFlow t u).2 (Z-U) = 0 := by
    have a := zero _ tr t
    rw [(actions (tr t)).1] at a
    rw [map_sub]
    exact (mul_eq_zero.mp a).resolve_left (hk 7).ne'
  have p := gauge_pos hk (u := q.liftFlow 0 u) (pos 0 0) (tr 0) (zu 0) (zero _ zu 0)
    (by rwa [q.lift_zero])
  refine ⟨by simpa using p,?_⟩
  let f := fun t => gauge k (q.liftFlow t u).2
  have c : Continuous f := by
    unfold f gauge
    have l : Continuous (fun t => q.liftFlow t u) :=
      q.lift_joint.comp (f := fun t => (t,u)) (continuous_id.prodMk continuous_const)
    fun_prop
  suffices f 0 < f 1 by simpa [f] using this
  apply grows c _ p
  intro t ht
  let y := fun s => q.liftFlow s (q.liftFlow t u)
  have eq : y 0 = q.liftFlow t u := q.lift_zero _
  have d : HasDerivAt y (coupled k m E R (y 0)) 0 := by
    rw [eq]
    exact q.lift_deriv hm h (q.physical hm h hu t).1
  have b := rise hk hm d (by rw [eq]; exact pos t) (by rw [eq]; exact tr t)
    (by rw [eq]; exact zero _ zu t) (by rw [eq]; exact ht)
  rw [eq] at b
  filter_upwards [b] with s hs
  unfold f
  rw [add_comm t,q.lift_add]
  exact hs

#print axioms increase

end Binding
end
end GlobalEnvZ.Variation
