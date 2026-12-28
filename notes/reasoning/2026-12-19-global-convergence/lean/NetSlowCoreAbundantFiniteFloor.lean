import NetSlowCoreAbundantFiniteTranslate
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

variable {y : ℝ → Species} {w : Species}

theorem amount_cont (v : Fin 11 → ℝ) : Continuous (amount v) := by
  unfold amount
  fun_prop

theorem Absolute.translated (ha : Absolute P L E N q (fun s => amount v (x s)))
    (tr : Translate x y) : Absolute P L E N q (fun s => amount v (y s)) := by
  have c := amount_cont v
  refine ⟨ha.rates,ha.he,ha.hn,?_,?_,?_,?_⟩
  · intro t i hi
    have cl : IsClosed {z | 0 ≤ amount v z i} :=
      isClosed_le continuous_const ((continuous_apply i).comp c)
    apply closure_minimal _ cl (tr.mem t)
    rintro _ ⟨s,rfl⟩
    exact ha.nonneg s i hi
  · intro t
    have cl : IsClosed {z | mass (amount v z) = E} := by
      apply isClosed_eq _ continuous_const
      unfold mass donorPool
      fun_prop
    apply closure_minimal _ cl (tr.mem t)
    rintro _ ⟨s,rfl⟩
    exact ha.totals s
  · intro t i
    exact tr.rows (fun z => poolRead q (amount v z) i) (fun z => poolDrive q (amount v z) 0 i)
      ((pool_read_cont i).comp (continuous_const.prodMk c))
      ((pool_drive_cont i).comp (continuous_const.prodMk (c.prodMk continuous_const)))
      (fun s => ha.rows s i) t
  exact tr.rows (fun z => amount v z 7)
    (fun z => amount v z 0*amount v z 6-(N+q 10+q 9)*amount v z 7)
    (by fun_prop) (by fun_prop) ha.binding

theorem System.adp_floor (h : System P L q v x) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) :
    ∃ δ > 0, ∀ z ∈ hull x, δ ≤ amount v z 0 := by
  have c : Continuous (fun z => amount v z 0) := (continuous_apply 0).comp (amount_cont v)
  obtain ⟨w,hw,low⟩ := (hull_compact h.box).exists_isMinOn
    ⟨x 0,subset_closure ⟨0,rfl⟩⟩ c.continuousOn
  obtain ⟨y,eq,tr⟩ := translate h.box hw
  refine ⟨amount v w 0,?_,fun _ hz => low hz⟩
  rw [← eq]
  exact ((h.absolute st).translated tr).adp_positive pw 0

#print axioms System.adp_floor
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
