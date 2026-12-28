import NetSlowCoreAbundantFisherReserves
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

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

def adj (ρ z w : ℝ) := ρ*(z*correct (w/z))
def cross (x z : ℝ) := (x-z)*Real.log x-entropy x+entropy z

theorem adj_deriv {z w : ℝ → ℝ} (ρ : ℝ) (p : 0 < z t) (j : 0 < w t)
    (d : HasDerivAt z a t) (e : HasDerivAt w b t) :
    HasDerivAt (fun s => adj ρ (z s) (w s)) (corrEnd ρ (z t) (w t) a b) t := by
  have f := (correct_deriv (div_pos j p)).comp t (e.div d p.ne')
  convert (d.mul f).const_mul ρ using 1
  all_goals rfl

theorem cross_deriv {x z : ℝ → ℝ} (p : 0 < x t) (j : 0 < z t)
    (d : HasDerivAt x r t) (e : HasDerivAt z a t) :
    HasDerivAt (fun s => cross (x s) (z s)) (crossEnd (x t) (z t) r a) t := by
  convert ((((d.sub e).mul (d.log p.ne')).sub ((entropy_deriv p).comp t d)).add
    ((entropy_deriv j).comp t e)) using 1
  all_goals try rfl
  simp only [crossEnd,Pi.sub_apply]
  ring

def charge (η σ : ℝ) (X R : Row) :=
  q 0*entStore g X + (η-σ)/2*infoStore g X R -
    (η-σ)*(adj (speedOf q) (drain g X) (pre g X) + q 0*cross (X 0) (drain g X))

def linearCharge (η σ : ℝ) (X R : Row) :=
  q 0*(quadStore g X/2)+(η-σ)/2*quadStore g R-(η-σ)*(q 0*((X 0-drain g X)^2/2))

end Fisher
#print axioms Fisher.adj_deriv
#print axioms Fisher.cross_deriv
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
