import NetSlowCoreAbundantRates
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

def balanced (u : Species) : Prop :=
  u 0+u 1+u 2+u 3+u 5+u 7 = 0 ∧ u 4+u 5+u 6+u 7 = 0

theorem AbundantPath.balanced_dev (u : AbundantPath P) (t : ℝ) : balanced (u.deviation t) := by
  have h := u.invariant.totals _ (u.mem t)
  have r (z : Species) (hz : envzCons z = ![u.sensor,u.regulator]) :
      z 0+z 1+z 2+z 3+z 5+z 7 = u.sensor ∧ z 4+z 5+z 6+z 7 = u.regulator :=
    ⟨congrFun hz 0,congrFun hz 1⟩
  unfold balanced deviation
  simp only [← add_div]
  constructor <;> rw [div_eq_zero_iff] <;> left <;> linarith only [r _ h,r _ u.totals]

theorem balanced_limit [f.NeBot]
    (tx : ∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (x t i))) (t : ℝ) :
    balanced (x t) := by
  have cl : IsClosed {z : Species | balanced z} := by
    simp only [balanced,ofPred_and]
    apply IsClosed.inter <;> exact isClosed_eq (by fun_prop) continuous_const
  have d : Tendsto (fun n => (p n).deviation t) f (𝓝 (x t)) := tendsto_pi_nhds.mpr (tx t)
  exact cl.mem_of_tendsto d (Eventually.of_forall fun n => (p n).balanced_dev t)

structure LimitSystem (P L : ℝ) (q : Fin 11 → ℝ) (x : ℝ → Species) : Prop where
  rates : q ∈ rateBox P L
  box : x ∈ pathBox P
  graph : ∃ φ ∈ splitFamily, ∀ t, x t 0 = φ (splitCoord (x t))
  totals : ∀ t, balanced (x t)
  rows : poolEquations q x

theorem limit_system (pw : 1 ≤ P) {D₀ : AbundantTrial P → Prop} (esc : escapes P D₀) :
    ∃ (p : ℕ → AbundantPath P) (f : Filter ℕ) (L : ℝ) (q : Fin 11 → ℝ) (x : ℝ → Species),
    (∀ n : ℕ, D₀ (p n).toAbundantTrial ∧ (n:ℝ)*(p n).sensor ≤ (p n).regulator ∧
      (n:ℝ) < (p n).rates 8*(p n).sensor) ∧
    f.NeBot ∧ f ≤ atTop ∧ 0 < L ∧ Tendsto (fun n => (p n).params) f (𝓝 q) ∧
    (∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (x t i))) ∧ LimitSystem P L q x := by
  obtain ⟨p,b,x,hx,φ,hφ,g,f,nf,hf,tx⟩ := escaping_limit pw esc
  have big := fun n => (b n).2.1
  obtain ⟨L,pl,q,hq,r,nr,rf,tr⟩ := param_cluster pw big hf
  have tend := fun t i => (tx t i).mono_left rf
  exact ⟨p,r,L,q,x,b,nr,rf.trans hf,pl,tr,tend,hq,hx,⟨φ,hφ,g⟩,
    balanced_limit tend,pool_limit pw big (rf.trans hf) hx tend tr⟩

#print axioms AbundantPath.balanced_dev
#print axioms balanced_limit
#print axioms limit_system
end
end GlobalEnvZ.Crossing.Net.SlowCore
