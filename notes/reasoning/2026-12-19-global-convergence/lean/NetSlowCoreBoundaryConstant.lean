import NetSlowCoreBoundaryReleaseODE
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
open Sensor

theorem constant_of_gain (mi : Minimal (invariant k m E R) S)
    (g : Species → ℝ) (cg : ∀ x ∈ S, ContinuousAt g x)
    (gain : ∀ (z : ℝ → Species), (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ t, ∃ v, HasDerivAt (fun i => g (z i)) v t ∧ 0 ≤ v) :
    ∀ x ∈ S, ∀ y ∈ S, g x = g y := by
  have cmp (x) (hx : x ∈ S) (y) (hy : y ∈ S) : g x ≤ g y := by
    obtain ⟨z,e,mem,d⟩ := mi.1.1.lift x hx
    have der := gain z mem d
    have mono : Monotone (fun t => g (z t)) := by
      apply monotone_of_deriv_nonneg (fun t => (der t).choose_spec.1.differentiableAt)
      intro t
      rw [(der t).choose_spec.1.deriv]
      exact (der t).choose_spec.2
    obtain ⟨ψ,l,t⟩ := (returns mi mem d y hy).exists_seq_tendsto
    apply ge_of_tendsto ((cg y hy).tendsto.comp l)
    filter_upwards [t.eventually (eventually_ge_atTop (0:ℝ))] with i hi
    simpa only [e,Function.comp_apply] using mono hi
  exact fun x hx y hy => le_antisymm (cmp x hx y hy) (cmp y hy x hx)

theorem total (u : Support k m E R S) (hx : x ∈ S) :
    x 4+x 5+x 6+x 7 = R := by
  have e := congrFun (u.totals x hx) 1
  simp [envzCons] at e
  linarith only [e]

variable {c : ℝ}

theorem falling (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R])
    (mi : Minimal (invariant k m E R) S)
    (hw : m = 0 → ∀ x ∈ S, 0 < Critical.W k x)
    (out : p ∉ S) (flat : ∀ x ∈ S, x 5 = c) :
    ∃ x ∈ S, velocity k m E R x 4 < 0 := by
  have u := support_of_core mi.1.1 mi.1.2
  by_contra! bad
  have eq := constant_of_gain mi (fun x => x 4) (fun _ _ => (continuous_apply 4).continuousAt)
    (fun z mem d t => ⟨_,hasDerivAt_pi.mp (d t) 4,bad _ (mem t)⟩)
  have dr := Flat.fixed_deriv u (fun x => x 4)
    (fun _ _ d => hasDerivAt_pi.mp d 4) eq
  have dc := Flat.fixed_deriv u (fun x => x 5)
    (fun _ _ d => hasDerivAt_pi.mp d 5) (fun a ha b hb => (flat a ha).trans (flat b hb).symm)
  have rel (x) (hx : x ∈ S) : k 10*x 7 = (k 7+m)*c + m*x 4-m*R := by
    have t := total u hx
    rw [flat x hx] at t
    linarith only [dr x hx,balance (flat x hx) (dc x hx) (total u hx),
      congrArg (fun a => m*a) t]
  obtain ⟨l,hl,a⟩ := core_joint hk hm he hp tp mi.1.1 mi.1.2 hw out one_ne_zero
  obtain ⟨r,hr,b⟩ := core_joint hk hm he hp tp mi.1.1 mi.1.2 hw out (s := -1) (by norm_num)
  have e : l 7 = r 7 := mul_left_cancel₀ (hk 10).ne' (by rw [rel l hl,rel r hr,eq l hl r hr])
  linarith only [e,(lt_min_iff.mp a).1,(lt_min_iff.mp b).1]

end Transfer
#print axioms Transfer.falling
#print axioms Transfer.constant_of_gain
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
