import NetSlowCoreAbundantFiniteCapacity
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

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

def signal (b ρ : ℝ) (z : Species) := scaled g b ρ (read q U V z)
def rate (v : Fin 11 → ℝ) (ρ : ℝ) (z : Species) := scaled g 0 ρ (speed q v U V z)

theorem signal_cont (v : Fin 11 → ℝ) (b ρ : ℝ) :
    Continuous (signal g b ρ) ∧ Continuous (rate g v ρ) := by
  obtain ⟨a,d⟩ := reading_cont q v U V
  constructor <;> apply continuous_pi <;> intro i <;> fin_cases i <;>
    simp [signal,rate,scaled] <;> fun_prop

theorem signal_deriv (h : System P L q v x) (w : Times q U V) (b ρ t : ℝ) (i : Fin 5) :
    HasDerivAt (fun s => signal g b ρ (x s) i) (rate g v ρ (x t) i) t := by
  have d := (read_deriv h w t).2
  have a (j : Fin 5) (k : ℝ) := (((d j).div_const k).const_mul ρ).const_add b
  fin_cases i
  · simpa [signal,rate,scaled] using ((d 0).const_mul ρ).const_add b
  · simpa [signal,rate,scaled] using a 1 g.z
  · simpa [signal,rate,scaled] using a 2 g.t
  · simpa [signal,rate,scaled] using a 3 g.i
  simpa [signal,rate,scaled] using a 4 g.j

theorem flow (h : System P L q v x) (w : Times q U V) (b ρ t : ℝ) (i : Fin 5) :
    outgoing (weights g) (signal g b ρ (x t)) i =
      (if i = 0 then ρ*input q (x t) else 0) - capacity g i*rate g v ρ (x t) i :=
  routing g (read_deriv h w t).1 b ρ i

theorem propagate (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P) (b ρ : ℝ)
    (low : ∀ z ∈ hull x, d ≤ b+ρ*z 0) :
    ∀ z ∈ hull x, ∀ i, d ≤ signal g b ρ z i := by
  have c := (signal_cont g v b ρ).1
  apply floor g pw h.rates (w.hv.trans w.ord) w.hv h.box c _ low
  intro i ne t
  rw [flow g h w,ite_eq_right ne,zero_sub,neg_neg]
  exact (signal_deriv g h w b ρ t i).const_mul _

end Circuit
#print axioms Circuit.propagate
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
