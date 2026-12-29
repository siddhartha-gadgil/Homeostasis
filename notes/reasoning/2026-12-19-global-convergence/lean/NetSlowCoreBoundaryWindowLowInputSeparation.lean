import NetSlowCoreBoundaryWindowLowInputCap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

variable {σ : ℝ}

theorem fraction_gap (hk : ∀ i, 0 < k i) (low : σ/2 ≤ k 2/(k 3+k 4))
    (small : δ ≤ 1/2) (gain : δ*(1+k 1/k 0) ≤ σ/4) : fraction k ≤ 1-δ := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have j := add_pos h3 h4
  have b := div_pos h2 j
  have a : 0 < 1+k 1/k 0 := by positivity
  have f : fraction k*(1+k 1/k 0+k 2/(k 3+k 4)) =
      k 4/(k 3+k 4)*(1+k 1/k 0) := by
    unfold fraction drive input
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (add_pos a b)
  linarith only [f,mul_le_mul_of_nonneg_left small b.le,low,gain,
    mul_le_mul_of_nonneg_right (show k 4/(k 3+k 4) ≤ 1 by
      rw [div_le_iff₀ j]; linarith only [h3]) a.le]

structure Separation (k : Nine.Rates) (η σ δ : ℝ) : Prop where
  dp : 0 < δ
  small : δ ≤ 1/2
  gain : δ*(1+k 1/k 0) ≤ σ/4
  tiny : 20*η < δ*σ
  capture : 200*input k ≤ σ*η*k 0
  hydro : 200*input k ≤ σ*η*k 10

theorem dual_donor (d : Assumptions k m E R η S v) (q : Dual k m M η σ S v)
    (sep : Separation k η σ δ) (hu : u ∈ S) : |u 3-v 3| ≤ σ*M := by
  by_contra! bad
  obtain ⟨x,hx,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |x 3-v 3|) by fun_prop).continuousOn
  have large := bad.trans_le (mx hu)
  obtain ⟨y,hy,a⟩ := forward_peak d q hx large.le
  obtain ⟨z,hz,b⟩ := reverse_peak d q hy
  have t : σ*M/2 < fraction k*|z 2-v 2| := by
    linarith only [a,b,large,mul_lt_mul_of_pos_right sep.tiny q.pos,
      mul_le_mul_of_nonneg_right sep.small (mul_pos q.sp q.pos).le,mul_pos d.ep q.pos]
  have H := add_pos (d.hk 3) (d.hk 4)
  have f := (drive_bounds d.hk).2.2.2.1
  have one : fraction k ≤ 1 := by linarith only [f.2,(Critical.coeff d.hk).2.1]
  have lo : σ/2 ≤ k 2/(k 3+k 4) := by
    rw [le_div_iff₀ H]
    apply le_of_mul_le_mul_right _ q.pos
    have h := mul_le_mul_of_nonneg_right one (abs_nonneg (z 2-v 2))
    linarith only [mul_lt_mul_of_pos_left (t.trans_le h) H,atp d q.all hz]
  have high : σ/2 ≤ k 4/(k 3+k 4) := by
    apply le_of_mul_le_mul_right _ q.pos
    have h : fraction k ≤ k 4/(k 3+k 4) := div_le_div_of_nonneg_right
      (sub_le_self _ (drive_bounds d.hk).1.le) H.le
    linarith only [t,mul_le_mul_of_nonneg_left (q.all z hz 2) f.1,
      mul_le_mul_of_nonneg_right h q.pos.le]
  have c : σ/2*k 2 ≤ input k := by
    unfold input
    rw [mul_comm (k 2),← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right high (d.hk 2).le
  have l : 100*k 2 ≤ η*k 0 := by
    apply le_of_mul_le_mul_left _ q.sp
    linarith only [c,sep.capture]
  have r : 100*k 2 ≤ η*k 10 := by
    apply le_of_mul_le_mul_left _ q.sp
    linarith only [c,sep.hydro]
  have bound := offset_cap d q l r (abs_nonneg (x 3-v 3)) (fun _ h => mx h) hz
  have g := fraction_gap d.hk lo sep.small sep.gain
  linarith only [a,b,mul_le_mul_of_nonneg_left bound f.1,
    mul_le_mul_of_nonneg_right g (abs_nonneg (x 3-v 3)),
    mul_le_mul_of_nonneg_right one (mul_pos d.ep q.pos).le,
    mul_lt_mul_of_pos_left large sep.dp,mul_lt_mul_of_pos_right sep.tiny q.pos,mul_pos d.ep q.pos]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.dual_donor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
