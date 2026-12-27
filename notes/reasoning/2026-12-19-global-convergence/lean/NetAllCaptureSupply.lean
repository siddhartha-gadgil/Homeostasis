import NetAllCaptureTest
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem minimum (hs : Core k m E R S) (hx : x ∈ S) (i : Fin 8) :
    ∃ z ∈ S, z i ≤ x i ∧ velocity k m E R z i = 0 := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨x,hx⟩ (continuous_apply i).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  refine ⟨z,hz,mn hx,?_⟩
  have loc : IsLocalMin (fun t => w t i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mn (cl t)
  simpa only [hw] using loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dw 0) i)

def cost (k : Nine.Rates) (R : ℝ) :=
  (k 1+k 2+1)*(k 0+1+k 8*R)

theorem supply {q : ℝ} (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 < m)
    (one : q ≤ 1) (cap : q*cost k R ≤ k 8*k 1*(m*E))
    (hs : Core k m E R S) (hx : x ∈ S) : q ≤ k 8*x 0+m := by
  have hn := hs.nonneg x hx
  rcases le_total 1 m with big|sm
  · linarith [mul_nonneg (hk 8).le (hn 0)]
  obtain ⟨a,ha,ax,da⟩ := minimum hs hx 0
  obtain ⟨z,hz,za,dz⟩ := minimum hs ha 1
  simp [velocity,envz_field] at da dz
  have na := hs.nonneg a ha
  have nz := hs.nonneg z hz
  have t : a 4+a 5+a 6+a 7 = R := congrFun (hs.totals a ha) 1
  have c := add_pos (add_pos (hk 1) (hk 2)) zero_lt_one
  have d := add_pos (add_pos (hk 0) zero_lt_one) (mul_pos (hk 8) hr)
  have z1 : m*E ≤ (k 1+k 2+1)*a 1 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left za c.le)
    linarith only [dz,mul_le_mul_of_nonneg_right sm (nz 1),mul_nonneg (hk 0).le (nz 0),
      mul_nonneg (hk 3).le (nz 2),mul_nonneg (hk 7).le (nz 5)]
  have a0 : k 1*a 1 ≤ (k 0+1+k 8*R)*x 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ax d.le)
    linarith only [da,mul_le_mul_of_nonneg_right sm (na 0),mul_nonneg (hk 9).le (na 7),
      mul_nonneg (hk 10).le (na 7),mul_le_mul_of_nonneg_left
        (show a 6 ≤ R by linarith [na 4,na 5,na 7]) (mul_nonneg (hk 8).le (na 0))]
  apply le_of_mul_le_mul_right _ (show 0 < cost k R from mul_pos c d)
  apply cap.trans
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left z1 (mul_pos (hk 8) (hk 1)).le,
    mul_le_mul_of_nonneg_left a0 (mul_pos (hk 8) c).le,mul_pos hm (mul_pos c d)]

#print axioms supply
end AllCapture
end
end GlobalEnvZ.Crossing.Net
