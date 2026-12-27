import NetBinding
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem sector {y r x h w : ℝ} (ny : 0 ≤ y) (hy : y ≤ r) (tw : w ≤ 1) :
    y*h*(x-h) ≤ r/(4-2*w)*((x-w/2*h)*(x-w/2*h)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith only [mul_nonneg ny (sq_nonneg (x-(2-w/2)*h)),
    mul_le_mul_of_nonneg_right hy (sq_nonneg (x-w/2*h))]

def Prices.tc (a : Prices k p) (R : ℝ) := a.c*k 5*(R/4)
def Prices.th (a : Prices k p) (b : Gains k m) (R : ℝ) := a.h*k 8*(R/(4-2*b.w))

def energy (k : Nine.Rates) (m E R : ℝ) (p : Species) (L : Lin) : Obs :=
  ⟨fun x => L (x.val-p)*L (velocity k m E R x.val),
    (L.continuous.comp (continuous_subtypeVal.sub continuous_const)).mul
    (L.continuous.comp ((smooth_velocity k m E R).continuous.comp continuous_subtypeVal))⟩

theorem energy_zero (st : Stationary k m μ) (p : Species) (L : Lin) :
    avg μ (energy k m E R p L) = 0 := linear_balance st p L _ (fun _ => rfl)

theorem cost (st : Stationary k m μ) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Gains k m) :
    let d := rms μ (dev E R p (pick 5))
    let e := rms μ (dev E R p (pick 7))
    m*(rms μ (dev E R p phos))^2+a.first m*d^2+a.last m*e^2 ≤
      a.tc R*(b.donor d e)^2+a.th b R*(b.g*d+b.w/2*e)^2 := by
  intro d e
  let L := dev E R p total
  let P := dev E R p phos
  let C := dev E R p (pick 5)
  let H := dev E R p (pick 7)
  let Q := dev E R p stock-(b.w/2) • H
  let ff := energy k m E R p phos + a.c • energy k m E R p (pick 5) +
    a.h • energy k m E R p (pick 7) + (m • (P*P)+a.first m • (C*C)+a.last m • (H*H))
  let gg := a.tc R • (L*L)+a.th b R • (Q*Q)
  have h : avg μ ff ≤ avg μ gg := by
    apply below
    intro x
    let z := x.val-p
    let v := velocity k m E R x.val
    change V z*V v+a.c*(z 5*v 5)+a.h*(z 7*v 7) +
      (m*(V z*V z)+a.first m*(z 5*z 5)+a.last m*(z 7*z 7)) ≤
      a.tc R*(U z*U z)+a.th b R*((X z-b.w/2*z 7)*(X z-b.w/2*z 7))
    rw [chemical hm hp a x.property]
    have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
    have nn : ∀ i, 0 ≤ x.val i := x.property.1
    have c := sector (x := -U z) (h := z 5) (nn 4) (show x.val 4 ≤ R by
      linarith only [rx,nn 5,nn 6,nn 7]) (show (0:ℝ) ≤ 1 by norm_num)
    have q := sector (x := X z) (h := z 7) (nn 6) (show x.val 6 ≤ R by
      linarith only [rx,nn 4,nn 5,nn 7]) b.top
    simp only [sub_zero,zero_div,zero_mul,mul_zero,neg_mul_neg] at c
    unfold Prices.tc Prices.th
    exact add_le_add ((mul_le_mul_of_nonneg_left c (mul_pos a.cp (hk 5)).le).trans_eq
      (mul_assoc _ _ _).symm) ((mul_le_mul_of_nonneg_left q (mul_pos a.hp (hk 8)).le).trans_eq
      (mul_assoc _ _ _).symm)
  unfold ff gg at h
  simp only [map_add,map_smul,smul_eq_mul,energy_zero st,rms_sq,zero_add,mul_zero,add_zero] at h
  obtain ⟨u,q⟩ := bounds st hk hp b
  rw [rms_sq] at q
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nn μ L) u 2)
    (mul_nonneg (mul_pos a.cp (hk 5)).le (by positivity)))
    (mul_le_mul_of_nonneg_left q (mul_nonneg (mul_pos a.hp (hk 8)).le
      (div_nonneg hr.le (by linarith [b.top])))))

#print axioms cost
end
end GlobalEnvZ.Crossing.Net
