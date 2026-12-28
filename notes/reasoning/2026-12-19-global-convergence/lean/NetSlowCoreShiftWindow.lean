import NetSlowCoreShiftUniform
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



def regularLimit (P B : ℝ) := 1+P+2*P^2+P^3+B*P

set_option maxHeartbeats 1800000 in
theorem regular_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (sm : m ≤ 1) (pa : 0 < v 0) (pb : 1 ≤ B)
    (lo : k 9+k 10 ≤ P*(k 8*v 0)) (hi : k 8*v 0 ≤ P*(k 9+k 10)) :
    RegularBounds k m (regularLimit P B) (B*v 0) v := by
  let T := regularLimit P B
  have pp := zero_lt_one.trans_le w.unit
  have pt : 0 < T := by unfold T regularLimit; have := zero_lt_one.trans_le pb; positivity
  have p3 := pow_pos pp 3
  have bp := mul_pos (zero_lt_one.trans_le pb) pp
  have mt : 1+P+2*P^2 ≤ T := by unfold T regularLimit; linarith only [p3,bp]
  have pt1 : P ≤ T := by linarith only [mt,sq_nonneg P]
  have pt2 : P^2 ≤ T := by linarith only [mt,sq_nonneg P,pp]
  have pt3 : P^3 ≤ T := by unfold T regularLimit; linarith only [bp,pp,sq_nonneg P]
  have bpt : B*P ≤ T := by unfold T regularLimit; linarith only [p3,pp,sq_nonneg P]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pos := mul_pos h8 pa
  have inv : 1 ≤ P^2*(k 8*v 0) := by
    linarith only [w.oi,mul_le_mul_of_nonneg_left lo pp.le,mul_pos pp h9]
  have a : k 1/k 0 ≤ P := (div_le_iff₀ h0).mpr w.ba
  have d : k 3/k 2 ≤ P := (div_le_iff₀ h2).mpr w.dc
  have c : 1/k 2 ≤ P := (div_le_iff₀ h2).mpr w.c
  have f : 1/k 4 ≤ P := (div_le_iff₀ h4).mpr w.fi
  have la : 1/P ≤ k 1/k 0 := (div_le_div_iff₀ pp h0).mpr (by linarith only [w.ab])
  have ld : 1/P ≤ k 3/k 2 := (div_le_div_iff₀ pp h2).mpr (by linarith only [w.cd])
  constructor
  · exact inv.trans (mul_le_mul_of_nonneg_right pt2 pos.le)
  · exact w.oi.trans (mul_le_mul_of_nonneg_right pt1 h10.le)
  · rw [div_eq_mul_one_div (k 1/k 0)]
    exact (mul_le_mul a c (by positivity) pp.le).trans (by rw [← pow_two]; exact pt2)
  · rw [div_eq_mul_one_div _ (k 4)]
    exact (mul_le_mul (mul_le_mul a d (by positivity) pp.le) f (by positivity)
      (mul_pos pp pp).le).trans (by rw [← pow_two,← pow_succ]; exact pt3)
  · change _ ≤ T*_
    linarith only [sm,inv,lo,mul_le_mul_of_nonneg_right mt pos.le]
  · exact (one_div_le_one_div_of_le pp pt1).trans la
  · apply le_trans _ (mul_le_mul la ld (by positivity) (by positivity))
    rw [← pow_two,one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) pt2
  · change 1/T ≤ _
    rw [le_div_iff₀ h8,le_div_iff₀ (mul_pos (zero_lt_one.trans_le pb) pa)]
    apply le_of_mul_le_mul_left _ pt
    have eq : T*(1/T*k 8*(B*v 0)) = B*(k 8*v 0) := by field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left hi (zero_le_one.trans pb),
      mul_le_mul_of_nonneg_right bpt (add_pos h9 h10).le]

#print axioms regular_window

end
end GlobalEnvZ.Crossing.Net.SlowCore
