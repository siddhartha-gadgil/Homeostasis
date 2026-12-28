import NetSlowCoreDamp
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

structure Band (k : Nine.Rates) (m l B : ℝ) (v u : Species) : Prop where
  low : l ≤ k 8*v 0
  high : k 8*v 0 ≤ B
  growth : m ≤ B
  free : l ≤ k 8*u 6
  top : k 8*u 6 ≤ B
  shift : l ≤ k 8*shifted v (u-v)

def dampFloor (k : Nine.Rates) (l B : ℝ) :=
  min (min l (weight3 k)) (min (k 1*k 2*k 4)
    (min (k 1*k 3*k 4) (weight3 k*k 9/B)))

def dampTop (k : Nine.Rates) (B : ℝ) := 3*B+k 9+k 10

theorem Band.pos (band : Band k m l B v u) (hk : ∀ i, 0 < k i) (pl : 0 < l) :
    0 < u 6 ∧ 0 < shifted v (u-v) :=
  ⟨pos_of_mul_pos_right (pl.trans_le band.free) (hk 8).le,
    pos_of_mul_pos_right (pl.trans_le band.shift) (hk 8).le⟩

set_option maxHeartbeats 1200000 in
theorem band_loss (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (pl : 0 < l) (pb : 0 < B)
    (band : Band k m l B v u) (pe : 0 < e)
    (pd : 0 < d) (lower : d ≤ dampFloor k l B)
    (cost : e*(d/2+dampTop k B+(dampTop k B)^2/d) ≤ d) :
    k 8*(e*d/2)*deviation (u-v) ≤ correctedLoss k m (k 8*e) v u := by
  simp only [dampFloor,le_min_iff] at lower
  obtain ⟨⟨dl,da⟩,dz,dt,dh⟩ := lower
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have np := pl.trans_le band.low
  have ny := pl.trans_le band.free
  have py := (band.pos hk pl).1
  have bh : k 8*d ≤ weight3 k*(k 9/(v 6+(u-v) 6)) := by
    rw [Pi.sub_apply,add_sub_cancel,← mul_div_assoc]
    apply (le_div_iff₀ py).mpr
    linarith only [mul_le_mul_of_nonneg_left band.top pd.le,(le_div_iff₀ pb).mp dh]
  let z := u-v
  have g := damping (Q := k 8*v 0+k 9+k 10+2*m) (N := k 10) pd pe
    (dl.trans band.low) ny.le (band.top.trans (show B ≤ dampTop k B by unfold dampTop; linarith))
    (by positivity) (by unfold dampTop; linarith only [band.high,band.growth])
    (by unfold dampTop; linarith) cost (z 0) (z 1) (z 2) (z 7) (Cut.total z)
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right da (sq_nonneg (z 0))) h8.le
  unfold weight3 at a
  unfold correctedLoss dissipation loss3 deviation
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left g h8.le,a,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dz (sq_nonneg (z 1))) h8.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dt (sq_nonneg (z 2))) h8.le,
    mul_le_mul_of_nonneg_right bh (sq_nonneg (z 7))]

#print axioms band_loss

end
end GlobalEnvZ.Crossing.Net.SlowCore
