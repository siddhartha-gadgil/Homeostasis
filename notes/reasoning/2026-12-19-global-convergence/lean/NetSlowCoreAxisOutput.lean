import NetSlowCoreAxisPair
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


theorem regulator_cap (hs : Core k m E R S) (hu : u ∈ S) :
    u 4 ≤ R ∧ u 6 ≤ R := by
  have n := hs.nonneg u hu
  have eq : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  constructor <;> linarith only [n 4,n 5,n 6,n 7,eq]

theorem removal_row (k : Nine.Rates) (m E R : ℝ) (u v : Species) :
    vel k m E R u v 7+(k 9+k 10+m+k 8*v 0)*(u-v) 7 =
      k 8*v 0*Cut.total (u-v)+k 8*u 6*(u-v) 0 := by
  simp [vel,velocity,envz_field,Cut.total]
  ring

set_option maxHeartbeats 1400000 in
theorem axis_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (weak : k 8*R*axisCost P < k 9+k 10)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) :
    |(u-v) 7| ≤ M := by
  obtain ⟨z,hz,e,b⟩ := six_coordinate hs hp hu 0
  change vel k m E R z v 7 = 0 at e
  have h (i) (hi : i ∈ S) : |(i-v) 7| ≤ |(z-v) 7| := b i hi
  apply (h u hu).trans
  by_contra! bad
  have pos := (abs_nonneg _).trans (bu u hu)
  have pd := pos.trans_lt bad
  have a := (axis_scale hk hm hs hp hz w o
    (fun i hi => (bu i hi).trans bad.le) h).1
  have r := removal_row k m E R z v
  rw [e,zero_add] at r
  have p := mul_pos (hk 8) (hp.1 0)
  have t := mul_nonneg (hk 8).le (hs.nonneg z hz 6)
  have l := congrArg abs r
  rw [abs_mul,abs_of_pos (by have := hk 9; have := hk 10; positivity :
    0 < k 9+k 10+m+k 8*v 0)] at l
  have q := l.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_mul (k 8*z 6),abs_of_pos p,abs_of_nonneg t] at q
  have v6 := mul_le_mul_of_nonneg_left (regulator_cap hs hz).2 (hk 8).le
  linarith only [q,mul_le_mul_of_nonneg_left ((bu z hz).trans bad.le) p.le,
    mul_le_mul_of_nonneg_right v6 (abs_nonneg ((z-v) 0)),
    mul_le_mul_of_nonneg_left a (t.trans v6),mul_lt_mul_of_pos_right weak pd,
    mul_nonneg hm pd.le]

#print axioms axis_output
end
end GlobalEnvZ.Crossing.Net.SlowCore
