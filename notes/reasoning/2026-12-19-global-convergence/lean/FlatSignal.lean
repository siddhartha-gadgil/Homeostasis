import FlatLimit
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor
theorem recurring_signal (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Minimal (invariant k m E R) S) (sub : S ⊆ closure (basin k m E R p))
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    ∃ a b L : ℝ, a < b ∧ 0 < L ∧
      ∀ z : ℝ → Species, (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ s, (∃ t ∈ Icc s (s+L), z t 6 < a) ∧ (∃ t ∈ Icc s (s+L), b < z t 6) := by
  obtain ⟨c,ne⟩ := h.1
  have pair : ∃ v ∈ S, ∃ w ∈ S, v 6 < w 6 := by
    by_contra! none
    obtain ⟨x,hx⟩ := ne
    have one := constant (of_core c ⟨x,hx⟩) hk hm he
      (y := x 6) (fun y hy => le_antisymm (none _ hx _ hy) (none _ hy _ hx))
    obtain ⟨g,hg,mg,dg⟩ := c.lift x hx
    have eq : g = fun _ => x := funext fun t => one (mg t) hx
    have d := dg 0
    rw [hg,eq] at d
    exact no x hx (d.unique (hasDerivAt_const _ _))
  obtain ⟨v,hv,w,hw,lt⟩ := pair
  let r := (w 6-v 6)/3
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨L,hL,hit⟩ := uniform_visits h sub hr
  refine ⟨v 6+r,w 6-r,L,by unfold r; linarith,hL,?_⟩
  intro z mz dz s
  obtain ⟨t,ht,hv'⟩ := hit z mz dz s v hv
  obtain ⟨u,hu,hw'⟩ := hit z mz dz s w hw
  have e := (dist_le_pi_dist (z t) v 6).trans_lt hv'
  have f := (dist_le_pi_dist (z u) w 6).trans_lt hw'
  rw [Real.dist_eq,abs_lt] at e f
  exact ⟨⟨t,ht,by linarith⟩,u,hu,by linarith⟩

#print axioms recurring_signal
end
end GlobalEnvZ.Flat
