import NetJointRateTrial
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

variable {c m' E' R' : ℝ} {k' : Nine.Rates}

theorem trial_bound (hc : 1 ≤ c) (hk : ∀ j, Within c (k j) (k' j))
    (hm : Within c m m') (hx : Growth.PositiveSteady k' m' E' R' x) :
    (∀ j, Within (c^10) (trial k m x j) (x j)) ∧
      Within (c^14) (W k m x) (U k m x+D k m x) := by
  have q := exact_trial (fun j => (hk j).right) hm.right hx
  have a := Within.refl (hx.1 0)
  have r := Within.refl (hx.1 4)
  have y := Within.refl (hx.1 6)
  have h : Within (c^2) (H k m x) (H k' m' x) := by
    simpa only [H,mul_one,pow_two] using (((hk 8).mul a).mul y).div (((hk 9).add (hk 10)).add hm)
  have cc : Within (c^4) (C k m x) (C k' m' x) := by
    have l : Within (c^3) (m*x 6) (m'*x 6) := by
      apply Within.widen (i := 1) _ hc (by norm_num)
      simpa only [pow_one,mul_one] using hm.mul y
    have g : Within (c^3) ((k 10+m)*H k m x) ((k' 10+m')*H k' m' x) := by
      rw [show c^3 = c*c^2 by ring]
      exact ((hk 10).add hm).mul h
    rw [show c^4 = c^3*c by ring]
    exact (l.add g).div (hk 7)
  have p : Within (c^6) (P k m x) (P k' m' x) := by
    rw [show c^6 = c*c^4*(c*1) by ring]
    exact ((((hk 6).add (hk 7)).add hm).mul cc).div ((hk 5).mul r)
  have t : Within (c^8) (T k m x) (T k' m' x) := by
    rw [show c^8 = c*c^6*c by ring]
    exact ((((hk 7).add hm).mul (cc.widen hc (by norm_num : (4:ℕ) ≤ 6))).add (hm.mul p)).div (hk 4)
  have z : Within (c^10) (Z k m x) (Z k' m' x) := by
    rw [show c^10 = c*c^8*c by ring]
    exact ((((hk 3).add (hk 4)).add hm).mul t).div (hk 2)
  constructor
  · intro j
    suffices f : Within (c^10) (trial k m x j) (trial k' m' x j) by rw [q.1] at f; exact f
    have e := one_le_pow₀ hc (n := 10)
    fin_cases j
    · exact a.mono e
    · exact z
    · exact t.widen hc (by norm_num)
    · exact p.widen hc (by norm_num)
    · exact r.mono e
    · exact cc.widen hc (by norm_num)
    · exact y.mono e
    · exact h.widen hc (by norm_num)
  have u : Within (c*c^2) (U k m x) (U k' m' x) :=
    ((hk 0).add hm).mul (a.mono (one_le_pow₀ hc))
  have d := hm.mul h
  have w : Within (c*c^10) (W k m x) (W k' m' x) := (hk 1).mul z
  rw [q.2] at w
  rw [show c^14 = c*c^10*(c*c^2) by ring]
  exact w.trans (u.add d).symm

#print axioms trial_bound
end JointRate
end
end GlobalEnvZ.Crossing.Net
