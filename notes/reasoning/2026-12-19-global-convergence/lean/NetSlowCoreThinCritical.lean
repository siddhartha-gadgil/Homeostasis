import NetSlowCoreThinDelay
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



theorem critical_extreme (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hs : Core k 0 E R S) (hu : u ∈ S) (pos : 0 < Critical.W k u)
    (ex : IsMinOn (Critical.W k) S u ∨ IsMaxOn (Critical.W k) S u) :
    u 6 = Growth.Y k := by
  obtain ⟨x,hx,mem,dx⟩ := hs.lift u hu
  have der := W_deriv (k := k) x _ 0 (hasDerivAt_pi.mp (dx 0))
  have loc : IsLocalExtr (fun t => Critical.W k (x t)) 0 := by
    rcases ex with h|h
    · left
      exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
    right
    exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
  have e := loc.hasDerivAt_eq_zero der
  rw [hx,Critical.drift hk,zero_mul,add_zero] at e
  have p := Core.adp hk he hs u hu pos
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos (Critical.coeff hk).2.2.2 p).ne')

set_option maxHeartbeats 1400000 in
theorem critical_compare (hk : ∀ i, 0 < k i)
    (tu : envzCons u = ![E,R]) (tv : envzCons v = ![E,R])
    (bd : ∀ i : Fin 6, i ≤ 3 → |six (u-v) i| ≤ D) :
    |Critical.W k u-Critical.W k v+(u-v) 6| ≤ (1+Cut.factor k)*D := by
  have a : u 4+u 5+u 6+u 7 = R := congrFun tu 1
  have b : v 4+v 5+v 6+v 7 = R := congrFun tv 1
  have eq : Critical.W k u-Critical.W k v+(u-v) 6 =
      Sensor.ratio k*six (u-v) 1+(1-Critical.τ k)*six (u-v) 2+
      Critical.τ k*six (u-v) 3+(Critical.β k-1)*six (u-v) 0 := by
    simp [Critical.W,six,mobile]
    linarith only [a,b]
  obtain ⟨pr,pt,pb,_⟩ := Critical.coeff hk
  have lt : 0 ≤ 1-Critical.τ k := by
    apply sub_nonneg.mpr
    rw [Critical.τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [hk 4]
  rw [eq]
  have g (i : Fin 6) (hi : i ≤ 3) (c : ℝ) (p : 0 ≤ c) :=
    abs_le.mp (show |c*six (u-v) i| ≤ c*D by
      rw [abs_mul,abs_of_nonneg p]; exact mul_le_mul_of_nonneg_left (bd i hi) p)
  unfold Cut.factor
  have z := abs_le.mp (bd 0 (by decide))
  apply abs_le.mpr
  constructor <;> linarith only [g 1 (by decide) _ pr.le,g 2 (by decide) _ lt,
    g 3 (by decide) _ pt.le,g 0 (by decide) _ pb.le,z.1,z.2]

#print axioms critical_extreme
#print axioms critical_compare

end
end GlobalEnvZ.Crossing.Net.SlowCore
