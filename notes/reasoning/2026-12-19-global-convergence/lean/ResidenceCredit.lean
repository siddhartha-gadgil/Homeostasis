import LeanTheory.Design.EnvZCycleGlobal
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section


theorem credit {K N T W S P β r a e : ℝ}
    (hK : 0 < K) (hN : 0 ≤ N) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hb : 1 ≤ 2*β) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (time : r*(T+W)+β*a = 1) (adp : a = P+r*S)
    (cost : e = max 0 ((K-N+r)/K-1))
    (test : 1 ≤ (2*K+N)*T + N*W + ((2*K+N)*β-K)*S) :
    a + e + 2*(r*W) ≤ 2 := by
  have b : 0 ≤ β := by linarith
  have slack : 0 ≤ (2*K+N)*β-K := by
    linarith only [mul_le_mul_of_nonneg_left hb hK.le,mul_nonneg hN b]
  rw [cost,← le_sub_iff_add_le,add_comm a,← le_sub_iff_add_le]
  apply max_le
  · linarith only [time,mul_nonneg hr hT,mul_le_mul_of_nonneg_right hb ha]
  rw [sub_le_iff_le_add,div_le_iff₀ hK]
  have gap : 0 ≤ ((2*K+N)*β-K)*(a-r*S) := mul_nonneg slack (by linarith only [adp,hP])
  linarith only [gap,mul_le_mul_of_nonneg_left test hr,
    congrArg (fun x => (2*K+N)*x) time]

#print axioms credit
end
end GlobalEnvZ.Residence
