import NetSlowCoreAbundantJetForm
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

def Chain (x : ℝ → Species) (X : Species → Vector) : Prop :=
  ∀ t (i : Fin 6), HasDerivAt (fun s => X (x s) i.castSucc) (X (x t) i.succ) t

set_option maxHeartbeats 3000000 in
theorem derivative_at (p b : Vector) (f : ℝ → Vector) (t : ℝ)
    (h : ∀ i : Fin 6, HasDerivAt (fun s => f s i.castSucc) (f t i.succ) t) :
    HasDerivAt (fun s => value p b (f s)) (change p b (f t)) t := by
  have c (i j : Fin 6) := (h i).mul (h j)
  exact (((((((((((((((((((((((c 0 0).div_const 2).const_mul (p 0*b 1+p 1*b 0)).add
    ((c 0 1).const_mul (p 0*b 2+p 2*b 0))).add
    (((c 0 2).sub ((c 1 1).div_const 2)).const_mul (p 0*b 3+p 3*b 0))).add
    (((c 0 3).sub (c 1 2)).const_mul (p 0*b 4+p 4*b 0))).add
    ((((c 0 4).sub (c 1 3)).add
    ((c 2 2).div_const 2)).const_mul (p 0*b 5+p 5*b 0))).add
    ((((c 0 5).sub (c 1 4)).add
    (c 2 3)).const_mul (p 0*b 6+p 6*b 0))).add
    (((c 1 1).div_const 2).const_mul (p 1*b 2+p 2*b 1))).add
    ((c 1 2).const_mul (p 1*b 3+p 3*b 1))).add
    (((c 1 3).sub ((c 2 2).div_const 2)).const_mul (p 1*b 4+p 4*b 1))).add
    (((c 1 4).sub (c 2 3)).const_mul (p 1*b 5+p 5*b 1))).add
    ((((c 1 5).sub (c 2 4)).add
    ((c 3 3).div_const 2)).const_mul (p 1*b 6+p 6*b 1))).add
    (((c 2 2).div_const 2).const_mul (p 2*b 3+p 3*b 2))).add
    ((c 2 3).const_mul (p 2*b 4+p 4*b 2))).add
    (((c 2 4).sub ((c 3 3).div_const 2)).const_mul (p 2*b 5+p 5*b 2))).add
    (((c 2 5).sub (c 3 4)).const_mul (p 2*b 6+p 6*b 2))).add
    (((c 3 3).div_const 2).const_mul (p 3*b 4+p 4*b 3))).add
    ((c 3 4).const_mul (p 3*b 5+p 5*b 3))).add
    (((c 3 5).sub ((c 4 4).div_const 2)).const_mul (p 3*b 6+p 6*b 3))).add
    (((c 4 4).div_const 2).const_mul (p 4*b 5+p 5*b 4))).add
    ((c 4 5).const_mul (p 4*b 6+p 6*b 4))).add
    (((c 5 5).div_const 2).const_mul (p 5*b 6+p 6*b 5)))

theorem derivative (p b : Vector) (h : Chain x X) (t : ℝ) :
    HasDerivAt (fun s => value p b (X (x s))) (change p b (X (x t))) t :=
  derivative_at p b (fun s => X (x s)) t (h t)

theorem value_cont (p b : Vector) (c : Continuous X) :
    Continuous (fun z => value p b (X z)) := by
  unfold value form
  fun_prop

end PhaseJet
#print axioms PhaseJet.derivative
#print axioms PhaseJet.value_cont
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
