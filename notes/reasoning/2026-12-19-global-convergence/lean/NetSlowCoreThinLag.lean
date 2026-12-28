import NetSlowCoreThinFreeGlobal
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


theorem lag_window (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) :
    ∃ b g d : ℝ, 0 < b ∧ 0 < g ∧ 0 < d ∧ k 0*d=1 ∧ k 2*g=k 1*d ∧
      k 4*b=k 3*g ∧ b+g+d ≤ delayLimit P := by
  let d := delayA k
  let g := k 1*d/k 2
  let b := k 3*g/k 4
  obtain ⟨ad,az,at'⟩ := delay_pos hk
  have pd : 0 < d := ad
  have pg : 0 < g := div_pos (mul_pos (hk 1) pd) (hk 2)
  have pb : 0 < b := div_pos (mul_pos (hk 3) pg) (hk 4)
  have zg : g ≤ delayZ k := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (hk 2).le
  have tb : b ≤ delayT k := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left zg (hk 3).le).trans (le_add_of_nonneg_left zero_le_one)) (hk 4).le
  refine ⟨b,g,d,pb,pg,pd,mul_div_cancel₀ _ (hk 0).ne',mul_div_cancel₀ _ (hk 2).ne',
    mul_div_cancel₀ _ (hk 4).ne',?_⟩
  unfold d
  linarith only [zg,tb,(window_delays hk w).2.1]

theorem union_core {V : Set Species} (hs : Core k m E R S) (hv : Core k m E R V) :
    Core k m E R (S ∪ V) := by
  refine ⟨hs.compact.union hv.compact,?_,?_,?_⟩
  · rintro z (h|h)
    · exact hs.totals z h
    exact hv.totals z h
  · rintro z (h|h)
    · exact hs.nonneg z h
    exact hv.nonneg z h
  rintro z (h|h)
  · obtain ⟨x,hx,mem,dx⟩ := hs.lift z h
    exact ⟨x,hx,fun t => Or.inl (mem t),dx⟩
  obtain ⟨x,hx,mem,dx⟩ := hv.lift z h
  exact ⟨x,hx,fun t => Or.inr (mem t),dx⟩

#print axioms lag_window
#print axioms union_core
end
end GlobalEnvZ.Crossing.Net.SlowCore
