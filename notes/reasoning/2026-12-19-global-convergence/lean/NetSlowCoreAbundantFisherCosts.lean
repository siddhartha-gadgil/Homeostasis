import NetSlowCoreAbundantFisherTransfer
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

theorem pre_pos (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X : Row} (p : ∀ i, 0 < X i) : 0 < pre g X :=
  mean_pos (mul_pos (speed_pos pw h) (box_positive pw h).1)
    (fun i => (feed_nonneg g h w i).1) (feed_sum g) p

theorem drain_pos (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X : Row} (p : ∀ i, 0 < X i) : 0 < drain g X :=
  mean_pos (box_positive pw h).1
    (Circuit.nonnegative g h (w.hv.trans w.ord) w.hv 0) (drain_sum g) p

theorem ent_tangent (pa : 0 < a) (pb : 0 < b) :
    entropy a-entropy b ≤ Real.log a*(a-b) := by
  have e := Real.log_le_sub_one_of_pos (div_pos pa pb)
  rw [Real.log_div pa.ne' pb.ne'] at e
  have d := mul_le_mul_of_nonneg_left e pb.le
  rw [mul_sub b (a/b),mul_div_cancel₀ _ pb.ne'] at d
  unfold entropy
  linarith only [d]

theorem info_tangent (pa : 0 < a) (pb : 0 < b) (r s : ℝ) :
    info a r-info b s ≤ -(r/a)^2*(a-b)+2*(r/a)*(r-s) := by
  unfold info
  field_simp
  linarith only [sq_nonneg (a*s-b*r)]

def entRate (X R : Row) := reserve g (fun i => Real.log (X i)*R i)
def infoRate (X R S : Row) :=
  reserve g (fun i => -(R i/X i)^2*R i+2*(R i/X i)*S i)
def quadRate (X R : Row) := reserve g (fun i => 2*X i*R i)

theorem costs (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X R S : Row} (r : Routed g X R) (s : Routed g R S) (p : ∀ i, 0 < X i) :
    entRate g X R ≤ entropy (X 0)-entropy (pre g X) ∧
    infoRate g X R S ≤ info (X 0) (R 0)-info (pre g X) (pre g R) := by
  have a := pre_pos g pw h w p
  constructor
  · simpa only [zero_mul,add_zero,entRate] using
      transfer g pw h w r s (fun x _ => entropy x) (fun i => Real.log (X i)) (fun _ => 0)
        (Real.log (pre g X)) 0 (fun i j => by simpa using ent_tangent (p i) (p j))
        (fun j => by simpa using ent_tangent a (p j))
  exact transfer g pw h w r s info (fun i => -(R i/X i)^2) (fun i => 2*(R i/X i))
    (-(pre g R/pre g X)^2) (2*(pre g R/pre g X))
    (fun i j => info_tangent (p i) (p j) _ _) (fun j => info_tangent a (p j) _ _)

theorem quad_cost (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X R S : Row} (r : Routed g X R) (v : Routed g R S) :
    quadRate g X R ≤ (X 0)^2-(pre g X)^2 := by
  have d (a b : ℝ) : a^2-b^2 ≤ 2*a*(a-b) := by linarith only [sq_nonneg (a-b)]

  simpa only [zero_mul,add_zero,quadRate] using
    transfer g pw h w r v (fun x _ => x^2) (fun i => 2*X i) (fun _ => 0)
      (2*pre g X) 0 (fun i j => by simpa using d (X i) (X j))
      (fun j => by simpa using d (pre g X) (X j))

end Fisher
#print axioms Fisher.costs
#print axioms Fisher.quad_cost
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
