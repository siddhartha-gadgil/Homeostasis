import NetSlowCoreBoundaryWindowLowInputStock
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

theorem difference (sel : 100*min (k 2) (k 4) ≤ ε*(k 3+k 4)) (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (top : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ L) (hu : u ∈ S) :
    4/5*ε*E-L ≤ u 4-u 3 := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (fun x : Species => x 4-x 3) by fun_prop).continuousOn
  apply le_trans _ (mx hu)
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMin (fun t => f t 4-f t 3) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero ((j 4).sub (j 3))
  rw [hf] at e
  simp [velocity,envz_field] at e
  have n := d.core.nonneg _ hz
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (d.core.totals _ hz) 1
  have hk := d.hk
  have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have out : k 10*z 7 ≤ input k*E := by
    linarith only [e,input_bound d.hk (supply d hz),
      mul_nonneg d.hm (show 0 ≤ R-z 4+z 3 by linarith only [tr,n 5,n 6,n 7,n 3])]
  have low : 100*z 7 ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (hk 10)
    linarith only [out,mul_le_mul_of_nonneg_right g.hydro d.he.le]
  have cut : Mobile.cut k ε ≤ 1 := by
    unfold Mobile.cut
    linarith only [b,mul_pos g.pos (Critical.coeff hk).2.2.1]
  have l := store sel d g top hz
  unfold adjusted Critical.W at l
  dsimp only
  linarith only [l,te,low,g.room,mul_pos g.pos d.he,
    mul_le_mul_of_nonneg_left (show z 0+z 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) g.pos.le,
    mul_le_mul_of_nonneg_right tau (n 2),mul_le_mul_of_nonneg_right cut (n 7),
    mul_le_mul_of_nonneg_right g.gain (add_nonneg (n 0) (n 7))]

theorem pool_peak (d : Assumptions k m E R η S v) (hu : u ∈ S) (a b : ℝ) :
    ∃ z ∈ S, a*velocity k m E R z 3+b*velocity k m E R z 5 = 0 ∧
      ∀ x ∈ S, a*x 3+b*x 5 ≤ a*z 3+b*z 5 := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => a*x 3+b*x 5) by fun_prop).continuousOn
  refine ⟨z,hz,?_,fun _ h => mx h⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => a*f t 3+b*f t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero (((j 3).const_mul a).add ((j 5).const_mul b))
  rwa [hf] at e

set_option maxHeartbeats 1800000 in
theorem weighted_pool (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (bound : ∀ z ∈ S, (∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ z 3+(1-weight k ε)*z 5) →
      100*z 5 ≤ 2*ε*E → ε*E/2 ≤ z 4)
    (c : 4*input k*E ≤ k 7*U) (p : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U)
    (hu : u ∈ S) : u 3+(1-weight k ε)*u 5 ≤ U := by
  let w := weight k ε
  obtain ⟨z,hz,eq,top⟩ := pool_peak d hu 1 (1-w)
  simp only [one_mul] at top eq
  have n := d.core.nonneg _ hz
  have hk := d.hk
  have j := add_pos (hk 6) (hk 7)
  have id : w*(k 6+k 7) = ε*k 7/10 := by
    unfold w weight
    field_simp
  have wp : 0 < w := (weights hk g).1
  have wl : w ≤ 1 := by unfold w; linarith [(weights hk g).2,g.one]
  have cost : w*k 5*z 3*z 4+1/2*k 7*z 5 ≤ input k*E := by
    simp [velocity,envz_field] at eq
    linarith only [eq,input_bound d.hk (supply d hz),
      congrArg (fun t => t*z 5) id,mul_le_mul_of_nonneg_right g.one (mul_nonneg (hk 7).le (n 5)),
      mul_nonneg (hk 7).le (n 5),mul_nonneg d.hm (n 3),
      mul_nonneg d.hm (mul_nonneg (sub_nonneg.mpr wl) (n 5))]
  have f : k 7*z 5 ≤ 2*input k*E := by
    linarith only [cost,mul_nonneg (mul_nonneg (mul_pos wp (hk 5)).le (n 3)) (n 4)]
  have small : 2*z 5 ≤ U := by
    apply le_of_mul_le_mul_left _ (hk 7)
    linarith only [f,c]
  have floor : ε*E/2 ≤ z 4 := by
    have l : 100*z 5 ≤ 2*ε*E := by
      apply le_of_mul_le_mul_left _ (hk 7)
      linarith only [f,mul_le_mul_of_nonneg_right g.transfer d.he.le]
    exact bound z hz top l
  have paid : w*k 5*z 3*(ε*E/2) ≤ input k*E := by
    linarith only [cost,mul_nonneg (hk 7).le (n 5),
      mul_le_mul_of_nonneg_left floor (mul_nonneg (mul_pos wp (hk 5)).le (n 3))]
  have tiny : 2*z 3 ≤ U := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos (sq_pos_of_pos g.pos) (hk 5)) (hk 7)) d.he)
    linarith only [mul_le_mul_of_nonneg_left paid j.le,mul_le_mul_of_nonneg_right p d.he.le,
      congrArg (fun t => t*k 5*z 3*ε*E) id]
  linarith only [top u hu,tiny,small,mul_nonneg wp.le (n 5)]

theorem pool_of_floor (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (bound : ∀ z ∈ S, (∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ z 3+(1-weight k ε)*z 5) →
      100*z 5 ≤ 2*ε*E → ε*E/2 ≤ z 4)
    (c : 4*input k*E ≤ k 7*U) (p : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U)
    (hu : u ∈ S) : u 3 ≤ U := by
  have wl : weight k ε ≤ 1 := by linarith [(weights d.hk g).2,g.one]
  linarith only [weighted_pool d g bound c p hu,
    mul_nonneg (sub_nonneg.mpr wl) (d.core.nonneg _ hu 5)]

theorem small_pool (sel : 100*min (k 2) (k 4) ≤ ε*(k 3+k 4)) (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (c : 4*input k*E ≤ k 7*U) (p : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U)
    (hu : u ∈ S) : u 3 ≤ U := by
  apply pool_of_floor d g _ c p hu
  intro z hz top l
  linarith only [difference sel d g top hz,l,mul_nonneg (weights d.hk g).1.le (d.core.nonneg _ hz 5),
    mul_pos g.pos d.he]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.small_pool
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
