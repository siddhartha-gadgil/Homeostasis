import NetSlowCoreBoundaryWindowLowInputPeakCost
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

structure Face (k : Nine.Rates) (m E R η M σ s L : ℝ) (S : Set Species)
    (v x : Species) : Prop where
  point : x ∈ S
  side : |s| = 1
  high : σ*M ≤ L
  gap : 20*η ≤ σ
  room : 200*η*E ≤ σ*v 4
  eq : donorStock k (velocity k m E R x) = 0
  value : s*(donorStock k x-donorStock k v) = L
  bound : ∀ z ∈ S, |donorStock k z-donorStock k v| ≤ L

theorem face_bounds (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (f : Face k m E R η M σ s L S v x) :
    L-6*η*M ≤ s*(x 3-v 3) ∧ (∀ z ∈ S, |z 3-v 3| ≤ L+6*η*M) ∧
    100*η*M ≤ s*(v 4-x 4) ∧ drive k*σ ≤ 2*share k*k 5*E := by
  have p := mul_pos d.ep q.pos
  have h := f.point
  have a : L-6*η*M ≤ s*(x 3-v 3) := by
    linarith only [f.value,(side f.side (stock_error d.hk q h)).2]
  refine ⟨a,?_,?_⟩
  · intro z hz
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (f.bound z hz),abs_le.mp (stock_error d.hk q hz)]
  have cost := donor_peak_cost d q h f.side f.eq
  rw [mul_assoc m s,f.value] at cost
  have gp := (drive_bounds d.hk).1
  have j := mul_pos (div_pos (d.hk 7) (add_pos (d.hk 6) (d.hk 7))) (d.hk 5)
  change 0 < share k*k 5 at j
  have l := f.high
  have b := mul_le_mul_of_nonneg_right f.gap q.pos.le
  have lp : 0 < L := by linarith only [l,b,p]
  have t : σ*M/2 ≤ s*(x 3-v 3)-2*η*M := by linarith only [l,b,a,p]
  have n := d.core.nonneg _ h
  have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ h) 0
  have le : x 3 ≤ E := by linarith only [te,n 0,n 1,n 2,n 5,n 7]
  have vp := d.ref.hp.1 4
  have prod : s*(x 3*x 4-v 3*v 4) < 0 := by
    apply neg_of_mul_neg_right _ j.le
    linarith only [cost,mul_pos gp (show 0 < s*(x 3-v 3)-2*η*M by linarith only [t,b,p]),
      mul_nonneg d.hm lp.le]
  constructor
  · by_contra! bad
    linarith only [prod,mul_le_mul_of_nonneg_right f.room q.pos.le,
      mul_le_mul_of_nonneg_left (show σ*M/2 ≤ s*(x 3-v 3) by linarith only [t,p]) vp.le,
      mul_le_mul_of_nonneg_left bad.le (n 3),mul_le_mul_of_nonneg_right le p.le]
  apply le_of_mul_le_mul_right _ q.pos
  have v4 : s*(v 4-x 4) ≤ M := by linarith only [(side f.side (q.all x h 4)).1]
  have w : -E*M ≤ s*(x 3*x 4-v 3*v 4) := by
    linarith only [mul_le_mul_of_nonneg_left v4 (n 3),mul_le_mul_of_nonneg_right le q.pos.le,
      mul_pos vp (show 0 < s*(x 3-v 3) by linarith only [a,lp,l,b,p])]
  linarith only [cost,mul_le_mul_of_nonneg_left w j.le,mul_le_mul_of_nonneg_left t gp.le,
    mul_nonneg d.hm lp.le]

theorem face_growth (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (f : Face k m E R η M σ s L S v x) :
    0 < m ∧ k 7*k 5*v 4*E ≤ 2*m*(E+R)*(k 5*v 4+k 6+k 7+m) := by
  obtain ⟨b,cap,low,_⟩ := face_bounds d q f
  rcases mild_or_growth d q cap with ⟨w,hw,h⟩|good
  · have a := (side f.side (h x f.point)).2
    linarith only [a,low,mul_pos d.ep q.pos,mul_le_mul_of_nonneg_left b (show 0 ≤ w by linarith [hw.1]),
      mul_le_mul_of_nonneg_right hw.2 (mul_pos d.ep q.pos).le]
  exact good

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.face_growth
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
