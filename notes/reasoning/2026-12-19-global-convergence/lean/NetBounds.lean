import NetGain
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

def Gains.donor (a : Gains k m) (c h : ℝ) := a.t*(a.r*(a.w*h+a.g*c)+a.l*c)+a.j*c

theorem bounds (st : Stationary k m μ) (hk : ∀ i, 0 < k i)
    (hp : Growth.PositiveSteady k m E R p) (a : Gains k m) :
    let X := dev E R p stock
    let U := dev E R p total
    let H := dev E R p (pick 7)
    let C := dev E R p (pick 5)
    rms μ U ≤ a.donor (rms μ C) (rms μ H) ∧
    avg μ ((X-(a.w/2) • H)*(X-(a.w/2) • H)) ≤ (a.g*rms μ C+a.w/2*rms μ H)^2 := by
  intro X U H C
  let Y := dev E R p mid
  obtain ⟨x,y,u⟩ := sensor_rows st hp
  have b := solve hk a (rms_nn μ X) (rms_nn μ Y) (rms_nn μ C) (rms_nn μ H)
    (b := avg μ (X*H)) (u := rms μ U)
    (x.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cs μ X Y) (hk 1).le)))
  have l : (k 2+k 3+m)*rms μ Y ≤ k 2*rms μ X+k 3*rms μ U+k 7*rms μ C := by
    apply cancel (rms_nn μ Y) (add_nonneg (add_nonneg
      (mul_nonneg (hk 2).le (rms_nn μ X)) (mul_nonneg (hk 3).le (rms_nn μ U)))
      (mul_nonneg (hk 7).le (rms_nn μ C)))
    change (k 2+k 3+m)*rms μ Y^2 = k 2*avg μ (Y*X)+k 3*avg μ (Y*U)+k 7*avg μ (Y*C) at y
    linarith only [y,mul_le_mul_of_nonneg_left (cs μ Y X) (hk 2).le,
      mul_le_mul_of_nonneg_left (cs μ Y U) (hk 3).le,
      mul_le_mul_of_nonneg_left (cs μ Y C) (hk 7).le]
  have l' : (k 4+m)*rms μ U ≤ k 4*rms μ Y+k 7*rms μ C := by
    apply cancel (rms_nn μ U) (add_nonneg (mul_nonneg (hk 4).le (rms_nn μ Y))
      (mul_nonneg (hk 7).le (rms_nn μ C)))
    change (k 4+m)*rms μ U^2 = k 4*avg μ (U*Y)+k 7*avg μ (U*C) at u
    linarith only [u,mul_le_mul_of_nonneg_left (cs μ U Y) (hk 4).le,
      mul_le_mul_of_nonneg_left (cs μ U C) (hk 7).le]
  obtain ⟨d,v⟩ := b l l' (cs μ X H)
  refine ⟨d,?_⟩
  rw [show (X-(a.w/2) • H)*(X-(a.w/2) • H) =
    X*X-a.w • (X*H)+(a.w/2)^2 • (H*H) by ext; simp; ring]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,rms_sq]
  linarith only [v]

#print axioms bounds
end
end GlobalEnvZ.Crossing.Net
