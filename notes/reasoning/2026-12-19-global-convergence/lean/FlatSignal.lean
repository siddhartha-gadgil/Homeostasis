import FlatLimit
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor
theorem Observer.recurring_signal (o : Observer) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Minimal (invariant k m E R) S) (sub : S ⊆ closure (basin k m E R p))
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    ∃ a b L : ℝ, a < b ∧ 0 < L ∧
      ∀ z : ℝ → Species, (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ s, (∃ t ∈ Icc s (s+L), o.read (z t) < a) ∧ (∃ t ∈ Icc s (s+L), b < o.read (z t)) := by
  obtain ⟨c,ne⟩ := h.1
  have pair : ∃ v ∈ S, ∃ w ∈ S, o.read v < o.read w := by
    by_contra! none
    obtain ⟨x,hx⟩ := ne
    have one := o.fixed (of_core c ⟨x,hx⟩) hk hm he
      (y := o.read x) (fun y hy => le_antisymm (none _ hx _ hy) (none _ hy _ hx))
    obtain ⟨g,hg,mg,dg⟩ := c.lift x hx
    have eq : g = fun _ => x := funext fun t => one (mg t) hx
    have d := dg 0
    rw [hg,eq] at d
    exact no x hx (d.unique (hasDerivAt_const _ _))
  obtain ⟨v,hv,w,hw,lt⟩ := pair
  let r := (o.read w-o.read v)/3
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨d,pd,cd⟩ := Metric.continuousAt_iff.mp (o.continuous.continuousAt (x := v)) r hr
  obtain ⟨l,pl,cl⟩ := Metric.continuousAt_iff.mp (o.continuous.continuousAt (x := w)) r hr
  obtain ⟨L,hL,hit⟩ := uniform_visits h sub (lt_min pd pl)
  refine ⟨o.read v+r,o.read w-r,L,by unfold r; linarith,hL,?_⟩
  intro z mz dz s
  obtain ⟨t,ht,hv'⟩ := hit z mz dz s v hv
  obtain ⟨u,hu,hw'⟩ := hit z mz dz s w hw
  have e := cd (lt_min_iff.mp hv').1
  have f := cl (lt_min_iff.mp hw').2
  rw [Real.dist_eq,abs_lt] at e f
  exact ⟨⟨t,ht,by linarith⟩,u,hu,by linarith⟩

theorem recurring_signal (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Minimal (invariant k m E R) S) (sub : S ⊆ closure (basin k m E R p))
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    ∃ a b L : ℝ, a < b ∧ 0 < L ∧
      ∀ z : ℝ → Species, (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ s, (∃ t ∈ Icc s (s+L), z t 6 < a) ∧ (∃ t ∈ Icc s (s+L), b < z t 6) :=
  Observer.recurring_signal free hk hm he h sub no

theorem total_recurring_signal (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : Minimal (invariant k m E R) S) (sub : S ⊆ closure (basin k m E R p))
    (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    ∃ a b L : ℝ, a < b ∧ 0 < L ∧
      ∀ z : ℝ → Species, (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ s, (∃ t ∈ Icc s (s+L), Total.output (z t) < a) ∧ (∃ t ∈ Icc s (s+L), b < Total.output (z t)) :=
  Observer.recurring_signal total hk hm he h sub no

#print axioms recurring_signal
#print axioms total_recurring_signal
end
end GlobalEnvZ.Flat
