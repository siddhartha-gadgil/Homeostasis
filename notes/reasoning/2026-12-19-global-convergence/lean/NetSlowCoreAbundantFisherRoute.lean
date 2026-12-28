import NetSlowCoreAbundantFisherWeights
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

def mean (c X : Row) (m : ℝ) := (∑ i, c i*X i)/m
def pre (X : Row) := mean (feed g) X (speedOf q*q 0)
def drain (X : Row) := mean (Circuit.weights g 0) X (q 0)

theorem mean_pos {c X : Row} (pm : 0 < m) (n : ∀ i, 0 ≤ c i) (e : ∑ i, c i = m)
    (p : ∀ i, 0 < X i) : 0 < mean c X m := by
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! z
    simp [z] at e
    exact pm.ne e
  exact div_pos (Finset.sum_pos' (fun j _ => mul_nonneg (n j) (p j).le)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (n i) hi.symm) (p i)⟩) pm

theorem drain_sum : ∑ i, Circuit.weights g 0 i = q 0 := by
  simp [Circuit.weights,Fin.sum_univ_succ]
  linarith only [g.total]

theorem port_eq (pa : 0 < q 0) (X : Row) :
    outgoing (Circuit.weights g) X 0 = q 0*(X 0-drain g X) := by
  unfold outgoing drain mean
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,drain_sum,mul_div_cancel₀ _ pa.ne']

def Routed (X R : Row) :=
  ∀ i, i ≠ 0 → outgoing (Circuit.weights g) X i = -Circuit.capacity g i*R i

theorem routed {X R : Row} (flow : ∀ i, outgoing (Circuit.weights g) X i =
    (if i = 0 then D else 0)-Circuit.capacity g i*R i) : Routed g X R := by
  intro i hi
  rw [flow,ite_eq_right hi,zero_sub,neg_mul]

theorem route_filter (pw : 1 ≤ P) (h : q ∈ rateBox P L) {X R : Row} (r : Routed g X R) :
    drain g R = speedOf q*(pre g X-drain g X) := by
  have pa := (box_positive pw h).1
  have ps := speed_pos pw h
  have a := dual g X
  rw [tilted,port_eq g pa,r 1 (by decide)] at a
  have k := balanced_sum g X
  simp [Fin.sum_univ_succ,port_eq g pa,r 1 (by decide),r 2 (by decide),
    r 3 (by decide),r 4 (by decide)] at k
  have e : ∑ i, Circuit.weights g 0 i*R i =
      speedOf q*q 0*(pre g X-drain g X) := by
    rw [mul_sub,pre,mean,mul_div_cancel₀ _ (mul_pos ps pa).ne']
    simp [Circuit.weights,Fin.sum_univ_succ]
    simp [Circuit.capacity,speedOf,Fin.sum_univ_succ] at a k
    unfold speedOf
    linarith only [a,congrArg (fun z => q 9*z) k]
  unfold drain mean
  rw [e]
  unfold drain mean
  field_simp

end Fisher
#print axioms Fisher.port_eq
#print axioms Fisher.route_filter
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
