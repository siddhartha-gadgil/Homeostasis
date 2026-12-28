import NetSlowCoreWeakPair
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

theorem capacity_compare (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0) :
    capacity k E R ≤ 4*(k 7*v 5+m*E)+2*speed k E R*stock v := by
  have n : ∀ i, 0 ≤ v i := hv.1
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have r : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have sn : 0 ≤ stock v := by unfold stock mobile; linarith only [n 0,n 1,n 2,n 6,n 7]
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have ps := speed_pos hk he hr
  rcases le_or_gt (min E R) (2*(v 5+stock v)) with l|l
  · have s : speed k E R ≤ k 7 := min_le_left _ _
    linarith only [cap_speed hk he hr,mul_le_mul_of_nonneg_left l ps.le,
      mul_le_mul_of_nonneg_right s (n 5),mul_nonneg h7.le (n 5),mul_nonneg hm he.le]
  obtain ⟨a,c⟩ := lt_min_iff.mp l
  unfold stock mobile at a c
  have e : E ≤ 2*v 3 := by linarith only [b,a,n 6]
  have f : R ≤ 2*v 4 := by linarith only [r,c,n 0,n 1,n 2]
  have g := mul_le_mul e f hr.le (he.le.trans e)
  have d : velocity k m E R v 5 = 0 := by rw [eq]; rfl
  simp [velocity,envz_field] at d
  have ev : v 5 ≤ E := by linarith only [b,n 0,n 1,n 2,n 3,n 7]
  apply le_trans (min_le_right _ _)
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*speed k E R*stock v))
  apply (div_le_iff₀ (add_pos h6 h7)).mpr
  linarith only [mul_le_mul_of_nonneg_left g (mul_pos h5 h7).le,
    congrArg (fun q => q*k 7) d,mul_le_mul_of_nonneg_left ev (mul_nonneg hm h7.le),
    show 0 ≤ m*E*k 6 by positivity]

#print axioms capacity_compare

end
end GlobalEnvZ.Crossing.Net.SlowCore
