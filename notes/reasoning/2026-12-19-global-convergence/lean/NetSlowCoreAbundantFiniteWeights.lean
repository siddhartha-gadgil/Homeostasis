import NetSlowCoreAbundantFiniteNetwork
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

structure Gains (q : Fin 11 → ℝ) (U V : ℝ) where
  z : ℝ
  t : ℝ
  i : ℝ
  j : ℝ
  pz : 0 < z
  pt : 0 < t
  pi : 0 < i
  pj : 0 < j
  total : q 0 = (q 1+q 9)*z+q 9*t+q 9*U*i+q 9*V*j
  atp : q 2*z = (q 3+q 4+q 9)*t
  first : q 4*t = (1+q 9*U)*i
  last : i = (1+q 9*V)*j

theorem gains (pw : 1 ≤ P) (h : q ∈ rateBox P L) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    Nonempty (Gains q U V) := by
  obtain ⟨pa,pb,pc,pd,pf,_⟩ := box_positive pw h
  have m := (h.1 9).1
  let j := q 4*q 2
  let i := (1+q 9*V)*j
  let T := (1+q 9*U)*((1+q 9*V)*q 2)
  let Z := (q 3+q 4+q 9)*((1+q 9*U)*(1+q 9*V))
  have pj : 0 < j := by unfold j; positivity
  have pi : 0 < i := by unfold i; positivity
  have pt : 0 < T := by unfold T; positivity
  have pz : 0 < Z := by unfold Z; positivity
  let K := (q 1+q 9)*Z+q 9*T+q 9*U*i+q 9*V*j
  have pk : 0 < K := by unfold K; positivity
  let M := q 0/K
  have pm : 0 < M := div_pos pa pk
  refine ⟨⟨Z*M,T*M,i*M,j*M,by positivity,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩⟩
  · calc
      q 0 = K*M := (mul_div_cancel₀ _ pk.ne').symm
      _ = _ := by unfold K; ring
  · unfold Z T; ring
  · unfold T i j; ring
  unfold i; ring

variable (g : Gains q U V)

def weights : Fin 5 → Fin 5 → ℝ :=
  ![![0,(q 1+q 9)*g.z,q 9*g.t,q 9*U*g.i,q 9*V*g.j],
    ![q 0,0,q 3*g.t,0,g.j],![0,q 2*g.z,0,0,0],
    ![0,0,q 4*g.t,0,0],![0,0,0,g.i,0] ]

def capacity : Fin 5 → ℝ := ![0,g.z,g.t,U*g.i,V*g.j]

theorem balance (i : Fin 5) : ∑ j, weights g i j = ∑ j, weights g j i := by
  fin_cases i <;> simp [weights,Fin.sum_univ_succ] <;>
    linarith only [g.total,g.atp,g.first,g.last]

theorem nonnegative (h : q ∈ rateBox P L) (hu : 0 ≤ U) (hv : 0 ≤ V) (i j : Fin 5) :
    0 ≤ weights g i j := by
  have a := (h.1 0).1
  have b := (h.1 1).1
  have c := (h.1 2).1
  have d := (h.1 3).1
  have e := (h.1 4).1
  have m := (h.1 9).1
  have z := g.pz
  have t := g.pt
  have u := g.pi
  have v := g.pj
  fin_cases i <;> fin_cases j <;> simp [weights] <;> positivity

end Circuit
#print axioms Circuit.gains
#print axioms Circuit.balance
#print axioms Circuit.nonnegative
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
