import NetSlowCoreAbundantDelaySigns
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace Delay
variable {G C F R m B O A l τ k p h w H n b c U V : ℝ}

def c₀ (H B b O c : ℝ) := H^2+B*b*H+O*B*b*c
def c₁ (H n B b O : ℝ) := n^2-2*H+B*(n-b)+O*B
def phaseGain (b h k w p : ℝ) := b*(h*k-k*w)-h*w+p*k

set_option maxHeartbeats 2200000 in
theorem margins (h₀ : Coeff R m B O k p h w H n b c) :
    0 < c₀ H B b O c*p^2-R*H*p+O*B*R*b*p*w ∧
    0 < c₀ H B b O c*(h^2-2*p*k)+c₁ H n B b O*p^2+
      R*(p+n*h+H*k)+O*B*R*phaseGain b h k w p ∧
    0 < c₀ H B b O c*k^2+c₁ H n B b O*(h^2-2*p*k)-R*k-O*B*R*k^2 ∧
    0 ≤ c₁ H n B b O*k^2 := by
  obtain ⟨pr,pm,pb,po',pk,pp,ph,pw,pH,pn,pos,pc,bc,gain,delay,shift,phase⟩ := h₀
  have hp := zero_lt_one.trans_le pp
  have ht := pr.trans_le pH
  have nt := pos.trans_le pn
  let L := h^2-2*p*k
  have l : 2*k ≤ L := by unfold L; linarith only [shift,delay,sq_nonneg (m*k)]
  have pl : 0 < L := by unfold L; linarith only [shift,delay,sq_pos_of_pos pw,sq_nonneg (m*k)]
  have d : 2*R+O*B ≤ c₁ H n B b O := by
    unfold c₁
    linarith only [gain,mul_nonneg pb.le (sub_nonneg.mpr pn)]
  have d0 : 0 < H^2+B*b*H := by positivity
  have d1 : 0 < c₁ H n B b O := lt_of_lt_of_le (by positivity) d
  have j : 0 ≤ b*c*L+R*phaseGain b h k w p := by
    unfold phaseGain
    have x : w^2 ≤ L+2*k := by unfold L; linarith only [shift,sq_nonneg (m*k)]
    rw [phase]
    linarith only [mul_le_mul_of_nonneg_right bc pl.le,mul_le_mul_of_nonneg_left x pr.le,
      mul_le_mul_of_nonneg_left l pr.le,mul_nonneg pr.le (by positivity : 0 ≤ b*m*k^2)]
  refine ⟨?_,?_,?_,by positivity⟩
  · have g : R ≤ H*p := pH.trans (le_mul_of_one_le_right ht.le pp)
    unfold c₀
    linarith only [mul_le_mul_of_nonneg_right g (mul_pos ht hp).le,
      (by positivity : 0 < (B*b*H+O*B*b*c)*p^2+O*B*R*b*p*w)]
  · change 0 < c₀ H B b O c*L+_+_+_
    unfold c₀
    linarith only [mul_le_mul_of_nonneg_left j (mul_pos po' pb).le,mul_pos d0 pl,
      (by positivity : 0 < c₁ H n B b O*p^2+R*(p+n*h+H*k))]
  change 0 < _+c₁ H n B b O*L-_-_
  unfold c₀
  linarith only [mul_le_mul_of_nonneg_right d pl.le,mul_le_mul_of_nonneg_left l pr.le,
    mul_pos pr pl,mul_pos (mul_pos po' pb) pl,mul_nonneg d0.le (sq_nonneg k),
    mul_le_mul_of_nonneg_right bc (by positivity : 0 ≤ O*B*k^2),
    (by positivity : 0 ≤ O*B*R*k^2)]

#print axioms margins
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
