import NetSlowCoreBoundaryWindowLowInputMild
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

def receive (k : Nine.Rates) (x : Species) :=
  x 4+(1-share k)*x 5+β k*x 7

def regulator (k : Nine.Rates) (a : ℝ) (x : Species) :=
  a*(Critical.W k x+donorStock k x)+(1-a)*receive k x

theorem receive_rate (hk : ∀ i, 0 < k i) :
    receive k (velocity k m E R x) =
      k 8*β k*x 0*x 6-share k*k 5*x 3*x 4+m*(R-receive k x) := by
  have t : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have j : share k*(k 6+k 7) = k 7 := div_mul_cancel₀ _ (add_pos (hk 6) (hk 7)).ne'
  simp [receive,velocity,envz_field]
  linarith only [congrArg (fun t => t*x 7) t,congrArg (fun t => t*x 5) j]

theorem regulator_rate (hk : ∀ i, 0 < k i)
    (te : x 0+x 1+x 2+x 3+x 5+x 7 = E) :
    regulator k a (velocity k m E R x) =
      k 8*β k*x 0*(x 6-a*Growth.Y k)-share k*k 5*x 3*x 4+
      a*(drive k*(E-x 3-x 5)-drive k/k 10*(k 4*x 2-m*R))+
      m*(a*E+R-regulator k a x) := by
  unfold regulator
  rw [Critical.drift hk,donor_rate hk te,receive_rate hk]
  ring

theorem regulator_deriv {f : ℝ → Species} {y : Species} (h : HasDerivAt f y 0) :
    HasDerivAt (fun t => regulator k a (f t)) (regulator k a y) 0 := by
  have j := hasDerivAt_pi.mp h
  have b : HasDerivAt (fun t => receive k (f t)) (receive k y) 0 :=
    ((j 4).add ((j 5).const_mul (1-share k))).add ((j 7).const_mul (β k))
  exact (((W_deriv f _ 0 j).add (donor_deriv h)).const_mul a).add (b.const_mul (1-a))

theorem regulator_error (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (ha : a ∈ Icc (0:ℝ) 1) (hu : u ∈ S) :
    |regulator k a u-regulator k a v-(u 4-v 4)| ≤ 10*η*M := by
  have hk := d.hk
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have t : β k ∈ Icc (0:ℝ) 1 :=
    ⟨(Critical.coeff hk).2.2.1.le,(div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])⟩
  have h := tiny_mul t (q.h u hu)
  have l (i) := tiny_mul (show ratio k ∈ Icc (0:ℝ) η from
    ⟨(Critical.coeff hk).1.le,d.load⟩) (q.all u hu i)
  have b : |(1-τ k)*(u 2-v 2)| ≤ η*M := by
    have t : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr t)]
    exact q.t u hu
  have e : |Critical.W k u+donorStock k u-(Critical.W k v+donorStock k v)-(u 4-v 4)| ≤ 10*η*M := by
    unfold Critical.W
    rw [abs_le]
    constructor <;> linarith only [te,tv,abs_le.mp b,abs_le.mp h,abs_le.mp (l 0),abs_le.mp (l 7),
      abs_le.mp (stock_error hk q hu)]
  have j := (drive_bounds hk).2.2.2.2
  have r : |receive k u-receive k v-(u 4-v 4)| ≤ 10*η*M := by
    unfold receive
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,mul_pos d.ep q.pos,
      abs_le.mp (tiny_mul (show 1-share k ∈ Icc (0:ℝ) 1 from
        ⟨by linarith [j.2],by linarith [j.1]⟩) (q.c u hu))]
  unfold regulator
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (tiny_mul (show a ∈ Icc (0:ℝ) a from ⟨ha.1,le_rfl⟩) e),
    abs_le.mp (tiny_mul (show 1-a ∈ Icc (0:ℝ) (1-a) from ⟨sub_nonneg.mpr ha.2,le_rfl⟩) r)]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.regulator_error
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
