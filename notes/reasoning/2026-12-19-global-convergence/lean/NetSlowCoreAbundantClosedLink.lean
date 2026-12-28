import NetSlowCoreAbundantLink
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


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem AbundantPath.bound_output (u : AbundantPath P) (t : ℝ)
    (h : u.regulator-u.path t 4 ≤ B*u.sensor) : u.path t 6 ≤ B*u.sensor := by
  have n := u.invariant.nonneg _ (u.mem t)
  have r : u.path t 4+u.path t 5+u.path t 6+u.path t 7 = u.regulator :=
    congrFun (u.invariant.totals _ (u.mem t)) 1
  linarith only [n 5,n 7,r,h]

set_option maxHeartbeats 1000000 in
theorem closed_link [f.NeBot] (pw : 1 ≤ P)
    (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator)
    (high : ∀ n : ℕ, (n:ℝ) < (p n).rates 8*(p n).sensor) (hf : f ≤ atTop)
    (tx : ∀ s i, Tendsto (fun n => (p n).deviation s i) f (𝓝 (x s i)))
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q)) (zero : q 9 = 0) :
    ∃ D > 0, ∀ t, |x t 6| ≤ D*|x t 0| := by
  obtain ⟨L,pl,run⟩ := abundant_reduction pw
  obtain ⟨A,_,test⟩ := run (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge A
  obtain ⟨B,pb,free⟩ := abundant_free pw
  have pp := zero_lt_one.trans_le pw
  let C := adpFactor P L
  have pc : 0 < C := by unfold C adpFactor inventoryLimit; positivity
  have m : Tendsto (fun n => (p n).growth) f (𝓝 0) := by
    rw [← zero]
    exact tendsto_pi_nhds.mp tr 9
  have sm : ∀ᶠ n in f, (p n).growth*P^4 ≤ 1/2 := by
    have h := m.mul_const (P^4)
    rw [zero_mul] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  have lim : Tendsto (fun n => (p n).rates 8*(p n).sensor) f atTop :=
    tendsto_atTop_mono (fun n => (high n).le) (tendsto_natCast_atTop_atTop.mono_left hf)
  have small := tendsto_const_nhds (x := 5*P) |>.div_atTop lim
  refine ⟨C*B,mul_pos pc pb,?_⟩
  intro t
  have h := (small.add ((tx t 0).abs.const_mul B)).const_mul C
  rw [zero_add,← mul_assoc] at h
  apply le_of_tendsto_of_tendsto (tx t 6).abs h
  filter_upwards [(eventually_ge_atTop N).filter_mono hf,sm] with n hn hsm
  let u := p n
  have a : A*u.sensor ≤ u.regulator :=
    (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.mpr hn)) u.he.le).trans (big n)
  have o := u.drift.2.2.2.2.2.2.2
  obtain ⟨_,_,lag,_,r⟩ := test u.positive u.exchange o u.he u.hr u.hm u.threshold a u.failure
  have res : u.regulator/2 ≤ u.ref 4 := by
    linarith only [(r _ u.invariant u.admissible u.ref u.included).1]
  have adp := adp_reserve u.positive u.hm u.hr u.exchange u.drift u.steady u.totals res lag hsm
  have y := (free u.positive u.exchange o u.he u.hr u.hm u.threshold u.failure).2
    _ u.invariant u.admissible _ (u.mem t)
  exact adp_link u pc adp t (u.bound_output t y)

#print axioms AbundantPath.bound_output
#print axioms closed_link
end
end GlobalEnvZ.Crossing.Net.SlowCore
