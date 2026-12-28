import NetSlowCoreAbundantFiniteStages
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

structure Times (q : Fin 11 → ℝ) (U V : ℝ) : Prop where
  hv : 0 ≤ V
  ord : V ≤ U
  add : U+V = q 5
  mul : U*V = q 5*q 6

def input (q : Fin 11 → ℝ) (z : Species) := -poolDrive q z 0 0

def read (q : Fin 11 → ℝ) (U V : ℝ) (z : Species) : Fin 5 → ℝ :=
  ![z 0,z 1,z 2,enterFlux q U V z,exitFlux q z]

def speed (q v : Fin 11 → ℝ) (U V : ℝ) (z : Species) : Fin 5 → ℝ :=
  ![-input q z-reaction q v z,
    q 0*z 0-(q 1+q 2+q 9)*z 1+q 3*z 2+exitFlux q z,Delay.atpRate q z,
    enterSpeed q U V z,exitSpeed q z]

theorem read_deriv (h : System P L q v x) (w : Times q U V) (t : ℝ) :
    Rows q U V (read q U V (x t)) (speed q v U V (x t)) (input q (x t)) ∧
    ∀ i, HasDerivAt (fun s => read q U V (x s) i) (speed q v U V (x t) i) t := by
  obtain ⟨di,dj,dh,e,l,r⟩ := stages h w.hv w.ord w.add w.mul t
  have b (s) : x s 0+x s 1+x s 2+donorPool (x s)+x s 7 = 0 := by
    unfold donorPool
    linarith only [(h.totals s).1]
  refine ⟨⟨?_,rfl,rfl,l,r⟩,?_⟩
  · simp [input,poolDrive,read]
    linarith only [congrArg (fun y => q 9*y) (b t),congrArg (fun y => q 9*y) e]
  intro i
  fin_cases i
  · convert (h.rows t 0).sub (h.binding t) using 1
    · funext s; simp [poolRead,read]
    simp [speed,input]
  · convert (((h.rows t 0).add (h.rows t 1)).add dh).neg using 1
    · funext s
      simp [poolRead,read]
      linarith only [b s]
    simp [poolDrive,speed]
    linarith only [congrArg (fun y => q 9*y) (b t)]
  · exact h.rows t 1
  · exact di
  exact dj

set_option maxHeartbeats 1000000 in
theorem reading_cont (q v : Fin 11 → ℝ) (U V : ℝ) :
    Continuous (read q U V) ∧ Continuous (speed q v U V) := by
  have cj : Continuous (Delay.flux q) := by
    unfold Delay.flux donorPool; split_ifs <;> fun_prop
  have ch : Continuous (Delay.donorRate q) := by
    unfold Delay.donorRate donorPool; fun_prop
  have cr : Continuous (Delay.fluxRate q) := by
    unfold Delay.fluxRate donorPool; split_ifs <;> fun_prop
  constructor <;> apply continuous_pi <;> intro i <;> fin_cases i <;>
    simp [read,speed,enterFlux,exitFlux,enterSpeed,exitSpeed,Delay.atpRate,input,
      poolDrive,reaction,donorPool] <;> (try split_ifs) <;> fun_prop

end Circuit
#print axioms Circuit.read_deriv
#print axioms Circuit.reading_cont
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
