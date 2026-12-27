import NetRatioCubeScale
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

def storage (L : ℝ) (k : Nine.Rates) (m : ℝ) :=
  let l := adp k m
  let d := atp k m
  let i := damp L (slow k m)
  let n := damp L (off k m)
  rescale (Cube.sym (weightsAt l d i n) d i n) l (1/L)

set_option maxHeartbeats 2500000 in
theorem row {L : ℝ} (hl : 1 ≤ L) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • base L))
    (ho : 80*(m*L) ≤ k 10) (hx : x ∈ pool E R) :
    let z := x-s • base L
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + Coupled.work (storage L k m) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000000/L*(V z*V z) ≤ 0 := by
  intro z v
  have pl : 0 < L := by linarith
  have pp : ∀ j, 0 < base L j := fun j => pos_of_mul_pos_right
    (show 0 < s*base L j from hp.1 j) hs.le
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • base L) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : 800*L*s = R := by rw [← rp]; simp [amount,base]; ring
  have nn : ∀ j, 0 ≤ x j := hx.1
  have le : x 4/s/L+x 6/s/L ≤ 800 := by
    rw [← add_div,← add_div,div_le_iff₀ pl,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]
  have hi := add_pos (add_pos (hk 7) (hk 6)) hm
  have hn := add_pos (add_pos (hk 10) (hk 9)) hm
  have ci : slow k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 6) hi).le,(div_le_one hi).mpr (by linarith [hk 7])⟩
  have cn : off k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 9) hn).le,(div_le_one hn).mpr (by linarith [hk 10])⟩
  have pt : 1/L ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pl).mpr hl⟩
  obtain ⟨_,_,ha,hd⟩ := rates hk hm hp
  have a := inside pt (div_nonneg (div_nonneg (nn 4) hs.le) pl.le)
    (div_nonneg (div_nonneg (nn 6) hs.le) pl.le) le hm (le_mul_of_one_le_right hm.le hl)
    ho ha hd (damp_mem hl ci) (damp_mem hl cn) (units L (coords z))
  unfold loss at a
  rw [change_units hl,← scale_motion hs pp,adjust_flow hk hm hp,compose,symmetric] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  have id (w : ℝ) : m*L/100000000*(w/L)^2 = m/100000000/L*(w*w) := by field_simp
  simp [units,coords,id] at a
  unfold v z storage
  simp only [one_div]
  linear_combination a

#print axioms row
end RatioCube
end
end GlobalEnvZ.Crossing.Net
