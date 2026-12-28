import NetSlowCoreAllSupply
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


theorem sensor_mid (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M)
    (bu : ∀ z ∈ S, |(z-v) 6+(z-v) 7| ≤ M)
    (bt : ∀ z ∈ S, |(z-v) 2| ≤ T)
    (hu : u ∈ S) : |(u-v) 0+(u-v) 7| ≤ M+T := by
  obtain ⟨w,hw,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |(z-v) 0+(z-v) 7|) by fun_prop).continuousOn
  obtain ⟨z,hz,l,e⟩ := row_abs hs (funext hp.2) hw 0 7
  apply (show |(u-v) 0+(u-v) 7| ≤ _ from mx hu).trans
  apply l.trans
  by_contra! bad
  have tn := (abs_nonneg _).trans (bt z hz)
  have bh := bound_complex hk hm hs hp hz (H := |(z-v) 0+(z-v) 7|)
    (fun _ ha => (mx ha).trans l) (fun a ha => (bu a ha).trans (by linarith))
  have eq : (k 0+k 1+m)*((z-v) 0+(z-v) 7) =
      k 0*(z-v) 7+k 1*(mobile (z-v)-(z-v) 2) := by
    simp [vel,velocity,envz_field] at e
    simp only [mobile,Pi.sub_apply]
    linarith only [e]
  have g := abs_add_le (k 0*(z-v) 7) (k 1*(mobile (z-v)-(z-v) 2))
  have pos := add_pos_of_pos_of_nonneg (add_pos (hk 0) (hk 1)) hm
  rw [← eq,abs_mul,abs_of_pos pos,abs_mul,abs_of_pos (hk 0),abs_mul,abs_of_pos (hk 1)] at g
  have lim := (abs_sub _ _).trans (add_le_add (bx z hz) (bt z hz))
  linarith only [g,mul_le_mul_of_nonneg_left bh (hk 0).le,
    mul_lt_mul_of_pos_left (lim.trans_lt bad) (hk 1),
    mul_nonneg hm (abs_nonneg ((z-v) 0+(z-v) 7))]

theorem sensor_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M)
    (bu : ∀ z ∈ S, |(z-v) 6+(z-v) 7| ≤ M)
    (hu : u ∈ S) : (k 3+k 4+m)*|(u-v) 2| ≤ 2*k 2*M := by
  obtain ⟨w,hw,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |(z-v) 2|) by fun_prop).continuousOn
  obtain ⟨z,hz,l,e⟩ := row_single hs (funext hp.2) hw 2
  have mid := sensor_mid hk hm hs hp bx bu (T := |(z-v) 2|) (fun _ ha => (mx ha).trans l) hz
  have pos := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  apply (mul_le_mul_of_nonneg_left ((mx hu).trans l) pos.le).trans
  have eq : (k 2+(k 3+k 4+m))*(z-v) 2 =
      k 2*(mobile (z-v)-((z-v) 0+(z-v) 7)) := by
    simp [vel,velocity,envz_field] at e
    simp only [mobile,Pi.sub_apply]
    linarith only [e]
  have g := congrArg abs eq
  rw [abs_mul,abs_of_pos (add_pos (hk 2) pos),abs_mul,abs_of_pos (hk 2)] at g
  have lim := (abs_sub _ _).trans (add_le_add (bx z hz) mid)
  linarith only [g,mul_le_mul_of_nonneg_left lim (hk 2).le]

#print axioms sensor_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
