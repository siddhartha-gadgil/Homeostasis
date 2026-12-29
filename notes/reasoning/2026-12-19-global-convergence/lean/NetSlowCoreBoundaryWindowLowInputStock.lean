import NetSlowCoreBoundaryWindowLowInputRigid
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

structure Gap (k : Nine.Rates) (E R ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  room : (1+ε/9)*Growth.Y k+ε*E ≤ R
  gain : ratio k ≤ ε/100
  drain : k 8*β k*Growth.Y k ≤ ε^2*k 10/800
  select : 100*min (k 2) (k 4) ≤ ε*(k 3+k 4)
  transfer : 100*input k ≤ ε*k 7
  hydro : 100*input k ≤ ε*k 10

theorem supply (d : Assumptions k m E R η S v) (hu : u ∈ S) :
    (k 3+k 4)*u 2 ≤ k 2*E := by
  obtain ⟨z,hz,mx,eq⟩ := component_peak 2 d.core hu
  have n := d.core.nonneg z hz
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  simp [velocity,envz_field] at eq
  linarith only [eq,mul_nonneg d.hm (n 2),mul_le_mul_of_nonneg_left (mx u hu)
    (add_pos (d.hk 3) (d.hk 4)).le,
    mul_le_mul_of_nonneg_left (show z 1 ≤ E by linarith only [te,n 0,n 2,n 3,n 5,n 7]) (d.hk 2).le]

def weight (k : Nine.Rates) (ε : ℝ) := ε*(k 7/(10*(k 6+k 7)))

theorem weights (hk : ∀ i, 0 < k i) (g : Gap k E R ε) :
    0 < weight k ε ∧ weight k ε ≤ ε/10 := by
  unfold weight
  have p := mul_pos (show (0:ℝ)<10 by norm_num) (add_pos (hk 6) (hk 7))
  refine ⟨mul_pos g.pos (div_pos (hk 7) p),?_⟩
  have l : k 7/(10*(k 6+k 7)) ≤ 1/10 := (div_le_iff₀ p).mpr (by linarith [hk 6])
  linarith only [mul_le_mul_of_nonneg_left l g.pos.le]

theorem store (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (top : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ L) (hu : u ∈ S) :
    E+R-(1+ε/9)*Growth.Y k-L-ε*E/8 ≤ adjusted k (Mobile.cut k ε) u := by
  obtain ⟨w,hw,l,bad|⟨y,h⟩⟩ := Mobile.store_bound d.hk d.hm d.he d.core d.stock g.pos g.one g.drain hu
  · have n := d.core.nonneg _ hu
    have le := mul_nonneg (show 0 ≤ 1-weight k ε by linarith [(weights d.hk g).2,g.one]) (n 5)
    linarith only [bad,l,top u hu,le,n 3,Growth.Y_pos d.hk,
      mul_pos g.pos (Growth.Y_pos d.hk),mul_pos g.pos d.he]
  have n := d.core.nonneg _ hw
  have te : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (d.core.totals _ hw) 0
  have tr : w 4+w 5+w 6+w 7 = R := congrFun (d.core.totals _ hw) 1
  have t : 100*(1-τ k)*w 2 ≤ ε*E := by
    have hk := d.hk
    have eq : (1-τ k)*(k 3+k 4) = k 4 := by
      unfold τ
      linarith only [div_mul_cancel₀ (k 3) (add_pos (hk 3) (hk 4)).ne']
    have le : k 4*w 2 ≤ min (k 2) (k 4)*E := by
      rw [min_mul_of_nonneg _ _ d.he.le]
      exact le_min (by linarith only [supply d hw,mul_nonneg (hk 3).le (n 2)])
        (mul_le_mul_of_nonneg_left (by linarith only [te,n 0,n 1,n 3,n 5,n 7]) (hk 4).le)
    apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
    linarith only [le,mul_le_mul_of_nonneg_right g.select d.he.le,congrArg (fun a => a*w 2) eq]
  obtain ⟨a,b,p,_⟩ := Critical.coeff d.hk
  have cut : 0 ≤ Mobile.cut k ε := mul_nonneg (by linarith [g.one]) p.le
  apply le_trans _ l
  unfold adjusted Critical.W
  linarith only [y,h,te,tr,top w hw,t,mul_nonneg a.le (add_nonneg (n 0) (n 7)),
    mul_nonneg b.le (n 2),mul_nonneg cut (n 7),mul_pos g.pos d.he,
    mul_le_mul_of_nonneg_right (weights d.hk g).2 (n 5),
    mul_le_mul_of_nonneg_left (show w 5 ≤ E by linarith only [te,n 0,n 1,n 2,n 3,n 7]) g.pos.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.store
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
