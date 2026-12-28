import NetSlowCoreBoundaryRimPush
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem escape (hm : 0 ≤ m) (h : Edge k m E R p S) :
    ∃ x ∈ S, ∃ v ∈ unit, ∀ t ≥ (0:ℝ), ∀ c : ℝ,
      1 ≤ ‖q.push t x v-c • velocity k m E R (q.move t x)‖ := by
  choose a y j b using fun n : ℕ => nearest q hm h
    (show 0 < 1/((n:ℝ)+1) by positivity)
  let d := fun n => dist (y n) (a n)
  let u := fun n => (d n)⁻¹ • (y n-a n)
  have pd (n) : 0 < d n := dist_pos.mpr (j n).diff
  have td : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (pd n).le) (fun n => (b n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have mem (n) : u n ∈ unit := by
    unfold u d
    rw [dist_eq_norm]
    exact normalize (by rw [map_sub,(j n).state.2,h.minimal.1.1.totals _ (j n).base,sub_self])
      (sub_ne_zero.mpr (j n).diff)
  have eq (n) : a n+d n • u n = y n := by
    unfold u
    rw [smul_inv_smul₀ (pd n).ne',add_sub_cancel]
  obtain ⟨⟨x,v⟩,⟨hx,hv⟩,ψ,inc,t⟩ :=
    (h.minimal.1.1.compact.prod compact_unit).tendsto_subseq
      (x := fun n => (a n,u n)) (fun n => ⟨(j n).base,mem n⟩)
  refine ⟨x,hx,v,hv,push_bound q hm h.minimal.1 hx (a := a ∘ ψ) (b := u ∘ ψ)
    t.fst_nhds t.snd_nhds (td.comp inc.tendsto_atTop) (fun _ => pd _) ?_ ?_⟩
  · intro n
    simp only [Function.comp_apply,eq]
    exact j _
  intro n
  simpa only [Metric.mem_sphere,dist_zero_right,Function.comp_apply] using (mem (ψ n)).1

end Rim
#print axioms Rim.escape
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
