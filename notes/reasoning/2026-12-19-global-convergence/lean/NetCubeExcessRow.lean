import NetCubeExcessLift
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def storage (p : Species) (k : Nine.Rates) (m b : ℝ) :=
  sym (price p (adp k m) (atp k m) (slow k m) (off k m) m (k 10) b) (atp k m) (slow k m) (off k m)

set_option maxHeartbeats 2000000 in
theorem row {b : ℝ} (pp : ∀ j, 0 < p j) (hb : p 3 ≤ b) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • raise p b)) (h : box p) (hc : Cube.box p)
    (ho : 80*m ≤ k 10) (hx : x ∈ pool E R) :
    let z := x-s • raise p b
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + Coupled.work (storage p k m b) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000000*(V z*V z) ≤ 0 := by
  intro z v
  have pr : 0 < amount p := by
    unfold amount
    exact add_pos (add_pos (add_pos (pp 4) (pp 5)) (pp 6)) (pp 7)
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • raise p b) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : amount p*s = R := by rw [← rp]; simp [amount,raise]; ring
  have nn : ∀ i, 0 ≤ x i := hx.1
  have le : x 4/s+x 6/s ≤ amount p := by
    rw [← add_div,div_le_iff₀ hs,eq]
    linarith only [rx,nn 5,nn 7]

  have hi := add_pos (add_pos (hk 7) (hk 6)) hm
  have hn := add_pos (add_pos (hk 10) (hk 9)) hm
  have ci : slow k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 6) hi).le,(div_le_one hi).mpr (by linarith [hk 7])⟩
  have cn : off k m ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (hk 9) hn).le,(div_le_one hn).mpr (by linarith [hk 10])⟩
  obtain ⟨_,_,hl,hd⟩ := rates hk hm hp
  obtain ⟨nnr,ls⟩ := shrink pp hb (div_nonneg (nn 4) hs.le) le
  have ny := div_nonneg (nn 6) hs.le
  have a := lift pp hb hm (hk 10)
    (Cube.inside pr nnr ny ls hm ho hc hl hd ci cn)
    (inside pr nnr ny ls hm ho h hl hd ci cn) (coords z)
  rw [← scale_motion hs (raise_pos pp hb),adjust_flow hk hm hp,Cube.join] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  simp [coords] at a
  unfold v z storage
  linear_combination a

#print axioms row
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
