import NetSlowCoreSixPeak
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


set_option maxHeartbeats 3000000 in
theorem six_inward_except (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (i : Fin 6) (low : i = 5 → u 6 ≤ v 0) (c : ℝ)
    (top : ∀ a, c*six (u-v) a ≤ M) (bot : ∀ a, -(c*six (u-v) a) ≤ M)
    (hit : c*six (u-v) i = M) (mn : 0 ≤ M)
    (eq : six (vel k m E R u v) i = 0)
    (fl : c*(k 7*(u-v) 5) ≤ L) (ln : 0 ≤ L) : m*M ≤ L := by
  have hn := hs.nonneg u hu
  fin_cases i
  · change six (vel k m E R u v) 0 = 0 at eq
    change c*six (u-v) 0 = M at hit
    have e : m*six (u-v) 0 = (k 8*v 6)*(six (u-v) 1-six (u-v) 0)+
        (k 8*u 0)*(six (u-v) 4-six (u-v) 0)+
        (k 9+k 10)*(0-six (u-v) 0) := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,ln,
      mul_le_mul_of_nonneg_left (top 1) (mul_pos (hk 8) (hp.1 6) |>.le),
      mul_le_mul_of_nonneg_left (top 4) (mul_nonneg (hk 8).le (hn 0)),
      mul_nonneg ((add_pos (hk 9) (hk 10)).le) mn]
  · change six (vel k m E R u v) 1 = 0 at eq
    change c*six (u-v) 1 = M at hit
    have e : m*six (u-v) 1 = (k 0)*(six (u-v) 0-six (u-v) 1)+
        (k 1)*(six (u-v) 2-six (u-v) 1) := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,ln,
      mul_le_mul_of_nonneg_left (top 0) ((hk 0).le),
      mul_le_mul_of_nonneg_left (top 2) ((hk 1).le)]
  · change six (vel k m E R u v) 2 = 0 at eq
    change c*six (u-v) 2 = M at hit
    have e : m*six (u-v) 2 = (k 2)*(six (u-v) 1-six (u-v) 2)+
        (k 3)*(six (u-v) 3-six (u-v) 2)+k 7*(u-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,fl,
      mul_le_mul_of_nonneg_left (top 1) ((hk 2).le),
      mul_le_mul_of_nonneg_left (top 3) ((hk 3).le)]
  · change six (vel k m E R u v) 3 = 0 at eq
    change c*six (u-v) 3 = M at hit
    have e : m*six (u-v) 3 = (k 4)*(six (u-v) 2-six (u-v) 3)+k 7*(u-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,fl,
      mul_le_mul_of_nonneg_left (top 2) ((hk 4).le)]
  · change six (vel k m E R u v) 4 = 0 at eq
    change c*six (u-v) 4 = M at hit
    have e : m*six (u-v) 4 = (k 10)*(six (u-v) 5-six (u-v) 4)+k 7*(u-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,fl,
      mul_le_mul_of_nonneg_left (top 5) ((hk 10).le)]
  · change six (vel k m E R u v) 5 = 0 at eq
    change c*six (u-v) 5 = M at hit
    have e : m*six (u-v) 5 = (k 9+k 8*u 6)*(six (u-v) 4-six (u-v) 5)+
        (k 8*u 6)*(-six (u-v) 1-six (u-v) 5)+
        (k 8*(v 0-u 6))*(0-six (u-v) 5)+k 7*(u-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at eq
      simp [six,mobile]
      linarith only [eq]
    have g := congrArg (fun f => c*f) e
    rw [← hit] at top bot mn ⊢
    linarith only [g,fl,
      mul_le_mul_of_nonneg_left (top 4) (add_nonneg (hk 9).le (mul_nonneg (hk 8).le (hn 6))),
      mul_le_mul_of_nonneg_left (bot 1) (mul_nonneg (hk 8).le (hn 6)),
      mul_nonneg (mul_nonneg (hk 8).le (sub_nonneg.mpr (low rfl))) mn]

theorem six_inward (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (low : u 6 ≤ v 0) (i : Fin 6) (c : ℝ)
    (top : ∀ a, c*six (u-v) a ≤ M) (bot : ∀ a, -(c*six (u-v) a) ≤ M)
    (hit : c*six (u-v) i = M) (mn : 0 ≤ M)
    (eq : six (vel k m E R u v) i = 0)
    (fl : c*(k 7*(u-v) 5) ≤ L) (ln : 0 ≤ L) : m*M ≤ L := by
  exact six_inward_except hk hs hp hu i (fun _ => low) c top bot hit mn eq fl ln

#print axioms six_inward

end
end GlobalEnvZ.Crossing.Net.SlowCore
