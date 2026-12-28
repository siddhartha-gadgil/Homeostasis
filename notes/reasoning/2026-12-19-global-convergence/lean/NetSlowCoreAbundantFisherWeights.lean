import NetSlowCoreAbundantFisherFilter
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

abbrev Row := Fin 5 → ℝ

def speedOf (q : Fin 11 → ℝ) := q 1+q 2+q 9
def tilt (q : Fin 11 → ℝ) : Row := ![0,q 2,q 1+q 2,q 1+q 2,q 1+q 2]
def feed : Row :=
  ![(q 1+q 9)*q 0,q 9*q 2*g.z,(q 1*q 3+q 9*(q 1+q 2))*g.t,
    q 9*(q 1+q 2)*U*g.i,(q 1+q 9*(q 1+q 2)*V)*g.j]

theorem speed_pos (pw : 1 ≤ P) (h : q ∈ rateBox P L) : 0 < speedOf q := by
  obtain ⟨_,b,c,_⟩ := box_positive pw h
  exact add_pos_of_pos_of_nonneg (add_pos b c) (h.1 9).1

theorem feed_nonneg (h : q ∈ rateBox P L) (w : Times q U V) (i : Fin 5) :
    0 ≤ feed g i ∧ 0 ≤ tilt q i := by
  have a := (h.1 0).1
  have b := (h.1 1).1
  have c := (h.1 2).1
  have d := (h.1 3).1
  have m := (h.1 9).1
  have u := w.hv.trans w.ord
  have v := w.hv
  have z := g.pz
  have t := g.pt
  have j := g.pj
  have k := g.pi
  fin_cases i <;> simp [feed,tilt] <;> first | positivity | constructor <;> positivity

theorem balanced_sum (X : Row) : ∑ i, outgoing (Circuit.weights g) X i = 0 := by
  unfold outgoing
  simp only [mul_sub,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,← Finset.sum_mul,Circuit.balance]

theorem tilted (X : Row) :
    ∑ i, tilt q i*outgoing (Circuit.weights g) X i =
      -(q 1+q 2)*outgoing (Circuit.weights g) X 0-q 1*outgoing (Circuit.weights g) X 1 := by
  have a := congrArg (fun t => (q 1+q 2)*t) (balanced_sum g X)
  simp [Fin.sum_univ_succ,-mul_eq_zero] at a
  simp [Fin.sum_univ_succ,tilt]
  linarith only [a]

theorem dual (X : Row) :
    ∑ i, tilt q i*outgoing (Circuit.weights g) X i =
      ∑ i, feed g i*X i-speedOf q*q 0*X 0 := by
  rw [tilted]
  simp [outgoing,feed,Circuit.weights,speedOf,Fin.sum_univ_succ]
  linarith only [congrArg (fun t => (q 1+q 2)*X 0*t) g.total,
    congrArg (fun t => q 1*X 1*t) (free_gain g)]

theorem feed_sum : ∑ i, feed g i = speedOf q*q 0 := by
  have e := dual g (fun _ => 1)
  simp [outgoing] at e
  linarith

end Fisher
#print axioms Fisher.feed_nonneg
#print axioms Fisher.dual
#print axioms Fisher.feed_sum
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
