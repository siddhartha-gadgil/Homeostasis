import NetSlowCoreBoundarySecantLimit
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem clock_deriv (hm : 0 ≤ m) (h : invariant k m E R S) (hx : x ∈ S)
    (t c : ℝ) (v : Species) :
    fderiv ℝ (Function.uncurry q.move) (t,x) (-c,v) =
      q.push t x v-c • velocity k m E R (q.move t x) := by
  let D := fderiv ℝ (Function.uncurry q.move) (t,x)
  have j := (q.move_regular.differentiable (by norm_num) (t,x)).hasFDerivAt
  have time : D (1,0) = velocity k m E R (q.move t x) :=
    (j.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl).unique
      (physical q hm h hx t).2
  have state : D (0,v) = q.push t x v := by
    have e := j.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    exact DFunLike.congr_fun (e.unique (q.move_diff t x).hasFDerivAt) v
  change D _ = _
  rw [show ((-c,v) : ℝ × Species) = (0,v)-c • (1,0) by ext <;> simp,
    map_sub,map_smul,state,time]

theorem push_bound (hm : 0 ≤ m) (h : invariant k m E R S) (hx : x ∈ S)
    {a b : ℕ → Species} {v : Species} {d : ℕ → ℝ}
    (u : Tendsto a atTop (𝓝 x)) (l : Tendsto b atTop (𝓝 v))
    (r : Tendsto d atTop (𝓝 0)) (p : ∀ n, 0 < d n)
    (j : ∀ n, Close q S (a n) (a n+d n • b n)) (one : ∀ n, ‖b n‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (c : ℝ) :
    1 ≤ ‖q.push t x v-c • velocity k m E R (q.move t x)‖ := by
  rw [← clock_deriv q hm h hx]
  have g : Tendsto (fun n => (t,a n+d n • b n)) atTop (𝓝 (t,x)) := by
    simpa using (tendsto_const_nhds (x := t)).prodMk_nhds (u.add (r.smul l))
  have e : Tendsto (fun n => (t+c*d n,a n)) atTop (𝓝 (t,x)) := by
    simpa using ((r.const_mul c).const_add t).prodMk_nhds u
  refine secant_bound (q.move_regular.contDiffAt.hasStrictFDerivAt
    (q.move_regular.differentiable (by norm_num) (t,x)).hasFDerivAt (by norm_num)) g e
    ((tendsto_const_nhds (x := -c)).prodMk_nhds l) p ?_ ?_
  · intro n
    apply Prod.ext <;> simp [mul_comm]
  intro n
  have m := (j n).min t ht _ (physical q hm h (j n).base (t+c*d n)).1
  rwa [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (p n).le,one,mul_one,
    dist_eq_norm] at m

end Rim
#print axioms Rim.push_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
