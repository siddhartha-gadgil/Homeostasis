import NetSlowCoreAxisLogScale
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

set_option maxHeartbeats 2400000 in
theorem LogScale.rows (s : LogScale k θ c P p a b) {X Y : Copy.Rows}
    (err : ∀ i, i ≠ 5 → |Y i-Center.field k θ 0 0 X i| ≤ ε) :
    let W := logMass θ p a b
    let f := logRead θ ε X
    let g := logRead θ 0 Y
    let r := θ*p*(k 9+k 10)
    let l := k 2*Critical.τ k
    |W 0*g 0-r*(f 1-f 0)| ≤ P*ε/3 ∧
    |W 1*g 1-r*(f 0-f 1)-k 1*(f 2-f 1)| ≤ P*ε/3 ∧
    |W 2*g 2-k 1*(f 1-f 2)-l*(f 3-f 2)-k 1*Sensor.ratio k*(X 0-X 1)/3| ≤ P*ε/3 ∧
    |W 3*g 3-l*(f 2-f 3)| ≤ P*ε/3 := by
  have pt := s.cp.trans_le s.theta
  have pp := pos_of_mul_pos_right (s.cp.trans_le s.off) pt.le
  have cost (i : Copy.Row) (hi : i ≠ 5) (r : ℝ) (pr : 0 < r) (rp : r ≤ P) :
      |r*(Y i-Center.field k θ 0 0 X i)/3| ≤ P*ε/3 := by
    rw [abs_div,abs_mul,abs_of_pos pr,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact div_le_div_of_nonneg_right (mul_le_mul rp (err i hi) (abs_nonneg _) (pr.le.trans rp))
      (by norm_num)
  have h := cost 4 (by decide) p pp s.po
  have z := cost 1 (by decide) 1 zero_lt_one s.unit
  have t := cost 3 (by decide) b (s.cp.trans_le s.atp) s.pb
  have x := cost 2 (by decide) a (s.cp.trans_le s.adp) s.pa
  norm_num [logRead,logMass,Center.field] at h z t x ⊢
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ h
    apply le_of_eq
    congr 1
    field_simp
    ring
  · apply le_trans _ x
    apply le_of_eq
    congr 1
    rw [show θ*p*(k 9+k 10) = θ*(a*(k 8*Growth.Y k)) by rw [← s.oh]; ring,← s.az]
    field_simp
    ring
  · apply le_trans _ z
    apply le_of_eq
    congr 1
    ring
  apply le_trans _ t
  apply le_of_eq
  congr 1
  rw [← s.zt]
  ring

#print axioms LogScale.rows

end
end GlobalEnvZ.Crossing.Net.SlowCore
