import NetSlowCoreBoundaryMinimum
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.CRN Matrix Robust Growth.Jacobian

set_option maxHeartbeats 600000 in
theorem neg_chord {P : Form} (q : Robust.Params) (p : Species)
    (neg : ∀ᶠ B in 𝓝 (full q.1 q.2.1 p), ∀ v : Species, envzCons v = 0 → v ≠ 0 →
      Robust.rate P B v < 0) :
    ∃ r > (0:ℝ), ∀ᶠ b in 𝓝 (q,p), ∀ x, dist x b.2 < r →
      ∀ v : Species, envzCons v = 0 → v ≠ 0 → Robust.rate P (linear b.1 x b.2) v < 0 := by
  let F := fun b : (Robust.Params × Species) × Species => (b.1.1,b.2+b.1.2,b.1.2)
  have c : Continuous F := by unfold F; fun_prop
  have e : linear q (0+p) p = full q.1 q.2.1 p := by
    unfold linear
    rw [zero_add,← two_smul ℝ p,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  rw [← e] at neg
  change ∀ᶠ B in 𝓝 (linear (F ((q,p),0)).1 (F ((q,p),0)).2.1 (F ((q,p),0)).2.2), _ at neg
  have ev := ((linear_cont.comp c).continuousAt (x := ((q,p),0))).eventually neg
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r,pr,?_⟩
  filter_upwards [hu] with b hb x hx
  have d : x-b.2 ∈ V := br (by rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm]; exact hx)
  have w := sub (show (b,x-b.2) ∈ U ×ˢ V from ⟨hb,d⟩)
  simpa only [Function.comp_apply,F,sub_add_cancel,Set.mem_ofPred_eq] using w

theorem uniform_gap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ δ > (0:ℝ), ∀ᶠ b in 𝓝 (((k,m,E,R) : Robust.Params),p),
      envzCons b.2 = ![b.1.2.2.1,b.1.2.2.2] → Robust.field b.1 b.2 = 0 →
      ∀ S, Robust.core b.1 S → b.2 ∉ S → ∀ x ∈ S, δ ≤ dist x b.2 := by
  obtain ⟨P,a,pa,low,neg⟩ := near_form hk hm hp
  obtain ⟨r,pr,ev⟩ := neg_chord (P := P) (k,m,E,R) p neg
  have e : quad P 0 < a*r^2 := by rw [show quad P 0 = 0 by simp [quad]]; positivity
  obtain ⟨δ,pd,small⟩ := Metric.mem_nhds_iff.mp
    ((continuous_quad P).continuousAt.preimage_mem_nhds (gt_mem_nhds e))
  refine ⟨δ,pd,?_⟩
  filter_upwards [ev] with b hb tp eq S h out x hx
  apply le_of_not_gt
  intro cl
  have d : x-b.2 ∈ Metric.ball (0:Species) δ := by
    rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm]
    exact cl
  exact (minimum_gap pa pr low h out tp eq hb x hx).not_gt (small d)

#print axioms neg_chord
#print axioms uniform_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
