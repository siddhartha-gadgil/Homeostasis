import NetSlowCoreAbundantFiniteMotion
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

def reference (v : Fin 11 → ℝ) : Species :=
  ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7]

def defect (u : AbundantPath P) := u.rates 8*captureError u.regulator u.ref

theorem defect_zero (pw : 1 ≤ P) (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator)
    (high : ∀ n, (p n).rates 8*(p n).sensor ≤ C) (hf : f ≤ atTop) :
    Tendsto (fun n => defect (p n)) f (𝓝 0) := by
  have pc := (mul_pos ((p 0).positive 8) (p 0).he).trans_le (high 0)
  obtain ⟨_,_,run⟩ := abundant_reduction pw
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  let δ := ε/2/C
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,_,test⟩ := run δ pd
  obtain ⟨N,hN⟩ := exists_nat_ge A
  filter_upwards [(eventually_ge_atTop N).filter_mono hf] with n hn
  let u := p n
  have a : A*u.sensor ≤ u.regulator :=
    (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.mpr hn)) u.he.le).trans (big n)
  have r := test u.positive u.exchange u.drift.2.2.2.2.2.2.2 u.he u.hr u.hm u.threshold a u.failure
  have b := (r.2.2.2.2 _ u.invariant u.admissible _ u.included).2.1
  change dist (defect u) 0 < ε
  rw [Real.dist_eq,sub_zero,defect,abs_mul,abs_of_pos (u.positive 8)]
  calc
    _ ≤ u.rates 8*(δ*u.sensor) := mul_le_mul_of_nonneg_left b (u.positive 8).le
    _ = δ*(u.rates 8*u.sensor) := by ring
    _ ≤ δ*C := mul_le_mul_of_nonneg_left (high n) pd.le
    _ < ε := by unfold δ; rw [div_mul_cancel₀ _ pc.ne']; exact half_lt_self pe

theorem steady_rows (u : AbundantPath P) (i : Fin 5) :
    poolDrive u.params (reference (values u)) (defect u) i = 0 := by
  have z := pool_field (m := u.growth) (E := u.sensor) u.positive u.hr u.ref i
  rw [show velocity u.rates u.growth u.sensor u.regulator u.ref = 0 from funext u.steady.2] at z
  change poolRead u.params 0 i = poolDrive u.params u.ref _ i at z
  fin_cases i <;> simp [poolRead,poolDrive,reference,values,defect,Cut.total,donorPool] at z ⊢ <;>
    linarith only [congrArg (fun r => u.rates 8*r) z]

theorem reference_limit [f.NeBot] (pw : 1 ≤ P)
    (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator)
    (high : ∀ n, (p n).rates 8*(p n).sensor ≤ C) (hf : f ≤ atTop)
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v)) (i : Fin 5) :
    poolDrive q (reference v) 0 i = 0 := by
  have c : Continuous reference := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [reference] <;> fun_prop
  have a := ((pool_drive_cont i).tendsto (q,reference v,0)).comp
    (tr.prodMk_nhds (((c.tendsto v).comp tv).prodMk_nhds (defect_zero pw big high hf)))
  exact tendsto_nhds_unique a (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (steady_rows (p n) i).symm))

#print axioms reference_limit
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
