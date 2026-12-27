import NetPartitionMix
import NetPartitionSym
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def storage (p : Species) (L b : ℝ) (k : Nine.Rates) (m : ℝ) :=
  let l := adp k m
  let d := atp k m
  let i := damp L (p 4) (p 5) (slow k m)
  let n := damp L (p 6) (p 7) (off k m)
  store p l d i n L (frac p L b m (k 10))

set_option maxHeartbeats 2500000 in
theorem row {L b : ℝ} (pos : ∀ j, 0 < p j) (ok : boxes p) (hl : 1 ≤ L) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • stretch p L b))
    (ho : 80*(m*L) ≤ k 10) (hx : x ∈ pool E R) :
    let z := x-s • stretch p L b
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + Coupled.work (storage p L b k m) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000000/L*(V z*V z) ≤ 0 := by
  intro z v
  have pl : 0 < L := by linarith
  have pp : ∀ j, 0 < stretch p L b j := fun j => pos_of_mul_pos_right
    (show 0 < s*stretch p L b j from hp.1 j) hs.le
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • stretch p L b) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : amount p*L*s = R := by rw [← rp]; simp [amount,stretch]; ring
  have nn : ∀ j, 0 ≤ x j := hx.1
  have le : x 4/s/L+x 6/s/L ≤ amount p := by
    rw [← add_div,← add_div,div_le_iff₀ pl,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]
  obtain ⟨pr,lr⟩ := Excess.shrink pos hb (div_nonneg (div_nonneg (nn 4) hs.le) pl.le) le
  have pa := (frac_spec pos hl hb hm (hk 10)).1
  have hi := add_pos (add_pos (hk 7) (hk 6)) hm
  have hn := add_pos (add_pos (hk 10) (hk 9)) hm
  have ci : slow k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 6) hi).le,(div_le_one hi).mpr (by linarith [hk 7])⟩
  have cn : off k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 9) hn).le,(div_le_one hn).mpr (by linarith [hk 10])⟩
  have pt : 1/L ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pl).mpr hl⟩
  obtain ⟨_,_,ha,hd⟩ := rates hk hm hp
  have pp0 : 0 < amount p := add_pos (add_pos (add_pos (pos 4) (pos 5)) (pos 6)) (pos 7)
  have go (t : ℝ) (ht : t ∈ ({0,1} : Set ℝ)) := endpoints pp0 ok ht pt pr
    (div_nonneg (div_nonneg (nn 6) hs.le) pl.le) lr hm (le_mul_of_one_le_right hm.le hl)
    ho ha hd (damp_mem hl (pos 4) (pos 5) ci) (damp_mem hl (pos 6) (pos 7) cn)
  have a := line_t pa (go 0 (by simp)) (go 1 (by simp)) (RatioCube.units L (coords z))
  unfold loss at a
  rw [change_units pos hl hb hm (hk 10),← scale_motion hs pp,adjust_flow hk hm hp,compose,symmetric] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  have id (w : ℝ) : m*L/100000000*(w/L)^2 = m/100000000/L*(w*w) := by field_simp
  simp [work,RatioCube.units,coords,id] at a
  unfold v z storage
  linear_combination a

#print axioms row

end Partition
end
end GlobalEnvZ.Crossing.Net
