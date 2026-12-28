import NetSlowCoreAbundantJetTest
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

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

inductive Reading (q : Fin 11 → ℝ) : (Species → ℝ) → Prop
  | adp : Reading q (fun z => z 0)
  | free : Reading q (fun z => z 1)
  | atp : Reading q (fun z => z 2)
  | output : Reading q (fun z => z 6)
  | bound : Reading q (fun z => z 7)
  | donor : Reading q donorPool
  | arrival : Reading q (exitFlux q)
  | const (a : ℝ) : Reading q (fun _ => a)
  | add {f g : Species → ℝ} : Reading q f → Reading q g → Reading q (fun z => f z+g z)
  | sub {f g : Species → ℝ} : Reading q f → Reading q g → Reading q (fun z => f z-g z)
  | mul {f g : Species → ℝ} : Reading q f → Reading q g → Reading q (fun z => f z*g z)

namespace Reading
variable {f : Species → ℝ}

theorem scale (a : ℝ) (h : Reading q f) : Reading q (fun z => a*f z) :=
  (const a).mul h

theorem divide (h : Reading q f) (a : ℝ) : Reading q (fun z => f z/a) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _)

theorem cont (h : Reading q f) : Continuous f := by
  induction h with
  | donor => unfold donorPool; fun_prop
  | arrival => exact (continuous_apply 4).comp (reading_cont q q 0 0).1
  | _ => fun_prop

theorem bind (q v : Fin 11 → ℝ) : Reading q (reaction q v) :=
  (((const (v 6)).add (output.scale (v 10))).mul adp |>.add (output.scale (v 0))).sub
    (bound.scale (v 9+q 10+q 9))

theorem transfer (q : Fin 11 → ℝ) :
    Reading q (fun z => q 4*z 2-q 9*donorPool z-exitFlux q z) :=
  ((atp.scale _).sub (donor.scale _)).sub arrival

theorem delivery (q : Fin 11 → ℝ) : Reading q (exitSpeed q) := by
  by_cases e : q 5 = 0
  · unfold exitSpeed
    simp only [e,ite_true,Delay.atpRate]
    exact ((free.scale _).sub (atp.scale _)).scale _
  have a : Reading q (Delay.flux q) := by
    have b := arrival (q := q)
    unfold exitFlux at b
    simpa only [ite_eq_right e] using b
  have d : Reading q (Delay.donorRate q) := by
    unfold Delay.donorRate
    simpa only [exitFlux,ite_eq_right e] using transfer q
  unfold exitSpeed Delay.fluxRate
  simp only [ite_eq_right e]
  split_ifs
  · exact d.divide _
  exact (donor.sub (a.scale _)).divide _

end Reading
end PhaseJet
#print axioms PhaseJet.Reading.delivery
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
