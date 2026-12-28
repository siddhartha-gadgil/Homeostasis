import NetSlowCoreAxisDrainBounds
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



set_option maxHeartbeats 2600000 in
theorem drain_local (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hs : Core k m E R S) (hu : u ∈ S) (low : 16*u 6 ≤ Growth.Y k) :
    drainPool k (velocity k m E R u)+d*mobile u+2*k 10*u 7 ≤ m*E+k 7*u 5 := by
  obtain ⟨z,t,y⟩ := Critical.Copy.identities hk
  have b : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have n := hs.nonneg u hu
  have a : 16*k 8*Critical.β k*u 6 ≤ k 0*Sensor.ratio k := by
    rw [← y]
    linarith only [mul_le_mul_of_nonneg_left low
      (Critical.coeff hk).2.2.2.le]
  have q := mul_nonneg hm ((n 0).trans (drain_bounds hk n).1)
  unfold drainPool at q
  simp [drainPool,mobile,velocity,envz_field]
  linarith only [q,congrArg (fun x => x*u 1) z,congrArg (fun x => x*u 2) t,
    congrArg (fun x => x*u 7) b,mul_le_mul_of_nonneg_right a (n 0),
    mul_le_mul_of_nonneg_right hd.adp (n 0),mul_le_mul_of_nonneg_right hd.free (n 1),
    mul_le_mul_of_nonneg_right hd.atp (n 2),mul_le_mul_of_nonneg_right hd.off (n 7),
    mul_nonneg (hk 10).le (n 7)]

theorem drain_drift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hs : Core k m E R S) (hu : u ∈ S) (low : 16*R ≤ Growth.Y k) :
    drainPool k (velocity k m E R u)+d*mobile u+2*k 10*u 7 ≤ m*E+k 7*u 5 :=
  drain_local hk hm hd hs hu (by linarith only [low,(regulator_cap hs hu).2])

#print axioms drain_local

set_option maxHeartbeats 2200000 in
theorem drain_full (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hs : Core k m E R S) (hu : u ∈ S) (low : 16*R ≤ Growth.Y k) :
    drainAll k (velocity k m E R u)+d*(mobile u+u 5)+drainBind k*u 3*u 4/2 ≤ m*(E+2*R) := by
  have n := hs.nonneg u hu
  have p := add_pos (hk 6) (hk 7)
  have f : (2-drainWeight k)*(k 6+k 7) = k 7/2 := by
    unfold drainWeight
    field_simp
    ring
  have g : (2-drainWeight k)*k 5 = drainBind k/2 := by
    unfold drainWeight drainBind
    field_simp
    ring
  have a := drain_drift hk hm hd hs hu low
  have b := mul_nonneg hm (sub_nonneg.mpr (drain_bounds hk n).2.2.1)
  simp [drainAll,velocity,envz_field] at a b ⊢
  linarith only [a,b,mul_nonneg hm (n 4),mul_le_mul_of_nonneg_right hd.cat (n 5),
    congrArg (fun x => x*u 5) f,congrArg (fun x => x*u 3*u 4) g]

#print axioms drain_drift
#print axioms drain_full

end
end GlobalEnvZ.Crossing.Net.SlowCore
