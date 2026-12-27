import NetClosedProfileUnits
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition

def coeff (p : Species) (L : ℝ) (k : Nine.Rates) (m : ℝ) :=
  let l := (1:ℝ)
  let d := atp k m
  let i := damp L (p 4) (p 5) (slow k m)
  let n := damp L (p 6) (p 7) (off k m)
  store p l d i n L 1

set_option maxHeartbeats 2500000 in
theorem row {L b : ℝ} (pos : ∀ j, 0 < p j) (ok : boxes p) (hl : 1 ≤ L) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : m = 0) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • stretch p L b))
    (tp : envzCons (s • stretch p L b) = ![E,R])
    (a : strict p 0 0 0 1 1 (amount p) 0) (hx : x ∈ pool E R) (fr : 0 < x 4) (ne : x ≠ s • stretch p L b) :
    let z := x-s • stretch p L b
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + Coupled.work (coeff p L k m) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) < 0 := by
  intro z v
  have pl : 0 < L := by linarith
  have pp : ∀ j, 0 < stretch p L b j := fun j => pos_of_mul_pos_right
    (show 0 < s*stretch p L b j from hp.1 j) hs.le
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • stretch p L b) = R := congrFun tp 1
  have eq : amount p*L*s = R := by rw [← rp]; simp [amount,stretch]; ring
  have nn : ∀ j, 0 ≤ x j := hx.1
  have le : x 4/s/L+x 6/s/L ≤ amount p := by
    rw [← add_div,← add_div,div_le_iff₀ pl,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]
  obtain ⟨_,lr⟩ := Excess.shrink pos hb (div_nonneg (div_nonneg (nn 4) hs.le) pl.le) le
  have pr : 0 < x 4/s/L*p 3/b := div_pos (mul_pos (div_pos (div_pos fr hs) pl) (pos 3)) ((pos 3).trans_le hb)
  have pp0 : 0 < amount p := add_pos (add_pos (add_pos (pos 4) (pos 5)) (pos 6)) (pos 7)
  have h : 0 ≤ m := hm.ge
  have ci : slow k m ∈ Ico (0:ℝ) 1 := by
    unfold slow
    have q := add_pos_of_pos_of_nonneg (add_pos (hk 7) (hk 6)) h
    exact ⟨(div_pos (hk 6) q).le,(div_lt_one q).mpr (by linarith [hk 7])⟩
  have cn : off k m ∈ Ico (0:ℝ) 1 := by
    unfold off
    have q := add_pos_of_pos_of_nonneg (add_pos (hk 10) (hk 9)) h
    exact ⟨(div_pos (hk 9) q).le,(div_lt_one q).mpr (by linarith [hk 10])⟩
  have cd : atp k m ∈ Ico (0:ℝ) 1 := by
    unfold atp
    have q := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) h
    exact ⟨(div_pos (hk 3) q).le,(div_lt_one q).mpr (by linarith [hk 4])⟩
  have cz : 1/L ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one pl).mpr hl⟩
  have low := inside pp0 ok pr (div_nonneg (div_nonneg (nn 6) hs.le) pl.le) lr a cd
    (damp_lt hl (pos 4) (pos 5) ci) (damp_lt hl (pos 6) (pos 7) cn) cz (hk 10)
    (RatioCube.units L (coords z)) (nonzero hl tp hx.2 ne)
  have ff : 1*(Excess.flux (stretch p L b) m (k 10)+m) = F p m (m*L) (k 10)+m := by
    simp [hm,F,Excess.flux,stretch]
  have ad : adp k m = 1 := by simp [hm,adp,(hk 0).ne']
  have mv := ClosedProfile.change_units pos hl hb ff (adp k m) (atp k m) (x 4/s) (x 6/s) (coords z)
  rw [← scale_motion hs pp,ClosedProfile.adjust_flow hk h hp,Partition.compose] at mv
  have e := ClosedProfile.translate hk h hp tp hx
  dsimp only at e
  unfold z at mv
  rw [e,ad] at mv
  simp only [hm,zero_mul] at mv low
  unfold Partition.loss at low
  unfold z at low
  rw [mv,Partition.symmetric] at low
  simp [Partition.work,RatioCube.units,coords] at low
  unfold v z coeff
  rw [hm]
  linear_combination low

#print axioms row
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
