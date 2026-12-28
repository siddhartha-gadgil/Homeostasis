import NetSlowCoreThinClosed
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


theorem drift_peak (hm : 0 ≤ m) (pa : 0 < a)
    (eq : a*y+b=m*W) (bd : |W+y| ≤ D) (bb : |b| ≤ B) :
    (m+a)*|W| ≤ (m+a)*D+B := by
  have dn := (abs_nonneg _).trans bd
  have h : (m+a)*W = a*(W+y)+b := by linarith only [eq]
  rw [← abs_of_pos (add_pos_of_nonneg_of_pos hm pa),← abs_mul,h,abs_of_pos
    (add_pos_of_nonneg_of_pos hm pa)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos pa]
  linarith only [mul_nonneg hm dn,mul_le_mul_of_nonneg_left bd pa.le,bb]

#print axioms drift_peak

set_option maxHeartbeats 1200000 in
theorem drift_extreme (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bd : ∀ i : Fin 6, i ≤ 3 → |six (u-v) i| ≤ D)
    (err : |k 8*Critical.β k*(u 0-v 0)*(u 6-Growth.Y k)| ≤ B)
    (ex : IsMinOn (Critical.W k) S u ∨ IsMaxOn (Critical.W k) S u) :
    (m+k 8*Critical.β k*v 0)*|Critical.W k u-Critical.W k v| ≤
      (m+k 8*Critical.β k*v 0)*((1+Cut.factor k)*D)+B := by
  obtain ⟨x,hx,mem,dx⟩ := hs.lift u hu
  have der := W_deriv (k := k) x _ 0 (hasDerivAt_pi.mp (dx 0))
  have loc : IsLocalExtr (fun t => Critical.W k (x t)) 0 := by
    rcases ex with h|h
    · left
      exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
    right
    exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
  have e := loc.hasDerivAt_eq_zero der
  rw [hx,Critical.drift hk] at e
  have h := Critical.drift (m := m) (E := E) (R := R) hk v
  rw [show velocity k m E R v = 0 from funext hp.2,
    show Critical.W k 0 = 0 by simp [Critical.W] ] at h
  refine drift_peak hm (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)) ?_
    (critical_compare hk (hs.totals u hu) tp bd) err
  rw [Pi.sub_apply]
  linarith only [e,h]

#print axioms drift_extreme
end
end GlobalEnvZ.Crossing.Net.SlowCore
