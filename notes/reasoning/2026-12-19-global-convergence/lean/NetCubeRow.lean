import NetCubeMotion
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def sym (q : Coeff) (d i n : ℝ) : Coeff :=
  ⟨q.a*(1-d),q.b*(1-d),q.d,q.e*(1-i),q.f*(1-n),q.g*(1-d),q.h,q.i*(1-i),q.j*(1-n),
    q.w,q.t*(1-d)*(1-n),q.u*(1-d)*(1-i),q.v*(1-i),q.n*(1-n),q.s*(1-i)*(1-n)⟩

theorem join (q : Coeff) (o d i n : ℝ) (v w : Vec) :
    pairing (charge q d i n v) (adjust o d i n w) =
      o*v 0*w 0 + Coupled.work (sym q d i n) (v 1) (v 2) (v 3) (v 4) (v 5)
        (w 1) (w 2) (w 3) (w 4) (w 5) := by
  simp [pairing,charge,adjust,Coupled.work,sym]
  ring

def storage (p : Species) (k : Nine.Rates) (m : ℝ) :=
  sym (weightsAt p (adp k m) (atp k m) (slow k m) (off k m)) (atp k m) (slow k m) (off k m)

set_option maxHeartbeats 2000000 in
theorem row (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : 0 < s)
    (hp : Growth.PositiveSteady k m E R (s • p)) (h : box p)
    (ho : 80*m ≤ k 10) (hx : x ∈ pool E R) :
    let z := x-s • p
    let v := velocity k m E R x
    k 10/(k 0+m)*(X z*X v) + Coupled.work (storage p k m) (Y z) (U z) (z 5) (z 7)
      (V z) (Y v) (U v) (v 5) (v 7) (V v) + m/100000000*(V z*V z) ≤ 0 := by
  intro z v
  have pp : ∀ i, 0 < p i := by
    intro i
    exact pos_of_mul_pos_right (show 0 < s*p i from hp.1 i) hs.le
  have pr : 0 < amount p := by
    unfold amount
    exact add_pos (add_pos (add_pos (pp 4) (pp 5)) (pp 6)) (pp 7)
  have rx : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have rp : amount (s • p) = R := congrFun (Critical.equilibrium_totals hm _ hp.2) 1
  have eq : amount p*s = R := by rw [← rp]; simp [amount]; ring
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
  have a := inside pr (div_nonneg (nn 4) hs.le) (div_nonneg (nn 6) hs.le) le hm ho h
    hl hd ci cn (coords z)
  unfold loss at a
  rw [← scale_motion hs pp,adjust_flow hk hm hp,join] at a
  have e := translate hk hm hp hx
  dsimp only at e
  unfold z at a
  rw [e] at a
  simp [coords] at a
  unfold v z storage
  linear_combination a

#print axioms row
end Cube
end
end GlobalEnvZ.Crossing.Net
