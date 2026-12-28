import NetSlowCoreAxisPairUniform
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


open Critical.Copy
variable {ν δ : ℝ}

theorem scarce_sensor (pw : 1 ≤ W) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      k 8*E < ε*(k 9+k 10) → Cut.ClassGlobal k m E R := by
  have p := zero_lt_one.trans_le pw
  obtain ⟨s,ps,slow⟩ := uniform_slow_transfer pw
  obtain ⟨T,_,a,pa,e,pe,time⟩ := time_uniform p (by positivity : 0 < 2/s)
  obtain ⟨q,pq,test⟩ := pair_uniform p pa
  obtain ⟨r,pr,trap⟩ := trap_uniform pw pq
  refine ⟨min q r,lt_min pq pr,?_⟩
  intro k m E R hk w o he hr hm hy dose
  by_contra bad
  have j : s ≤ k 7 := (le_of_not_gt (fun h => bad (slow hk w o he hr hm hy h))).trans
    (min_le_left _ _)
  have pj := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ps j
  have contract : TimeContracts k a := by
    refine ⟨T,?_⟩
    intro X V h b i j
    exact (time hk w o pj h b i j).trans (by linarith only [pe])
  have n := add_pos (hk 9) (hk 10)
  have g := center_failure hk hm he hr w o bad
  have t := trap hk w o he hr hm hy
    (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) n.le)) bad
  apply bad
  apply Cut.class_global hk he hr hm hy
  intro S hs hw
  obtain ⟨b,ν,B,d,h,sp,sd⟩ := test (E := E) hk w o (core_adp_cap hs)
    (dose.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n.le)) g (t S hs hw)
  exact pair_collapse hk he hr hm h hs contract sp sd hw

theorem uniform_axes (pw : 1 ≤ W) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      k 8*min E R < ε*(k 9+k 10) → Cut.ClassGlobal k m E R := by
  obtain ⟨a,pa,sensor⟩ := scarce_sensor pw
  obtain ⟨b,pb,reg⟩ := scarce_regulator pw
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro k m E R hk w o he hr hm hy dose
  have n := add_pos (hk 9) (hk 10)
  rcases le_total E R with h|h
  · rw [min_eq_left h] at dose
    exact sensor hk w o he hr hm hy
      (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) n.le))
  rw [min_eq_right h] at dose
  obtain ⟨low,stable⟩ := reg hk w o he hr
    (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) n.le))
  exact stable m (hm.lt_of_ne (fun e => (hy e.symm).asymm low))

#print axioms scarce_sensor
#print axioms uniform_axes
end
end GlobalEnvZ.Crossing.Net.SlowCore
