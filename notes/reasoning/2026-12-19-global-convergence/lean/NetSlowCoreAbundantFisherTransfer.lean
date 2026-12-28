import NetSlowCoreAbundantFisherRoute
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

def reserve (X : Row) :=
  mean (fun i => tilt q i*Circuit.capacity g i) X (speedOf q*q 0)

theorem mean_deriv {X : ℝ → Row} {R : Row}
    (d : ∀ i, HasDerivAt (fun s => X s i) (R i) t) (c : Row) (m : ℝ) :
    HasDerivAt (fun s => mean c (X s) m) (mean c R m) t :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (d i).const_mul (c i))).div_const m

theorem transfer (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    {X R S : Row} (r : Routed g X R) (s : Routed g R S)
    (F : ℝ → ℝ → ℝ) (a b : Row) (l k : ℝ)
    (upper : ∀ i j, F (X i) (R i)-F (X j) (R j) ≤
      a i*(X i-X j)+b i*(R i-R j))
    (lower : ∀ j, F (pre g X) (pre g R)-F (X j) (R j) ≤
      l*(pre g X-X j)+k*(pre g R-R j)) :
    reserve g (fun i => a i*R i+b i*S i) ≤ F (X 0) (R 0)-F (pre g X) (pre g R) := by
  let Y := fun i => F (X i) (R i)
  let M := speedOf q*q 0
  have pm : 0 < M := mul_pos (speed_pos pw h) (box_positive pw h).1
  have step (i) : tilt q i*outgoing (Circuit.weights g) Y i ≤
      -(tilt q i*Circuit.capacity g i*(a i*R i+b i*S i)) := by
    by_cases z : i = 0
    · simp [z,tilt]
    have e := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (upper i j) (Circuit.nonnegative g h (w.hv.trans w.ord) w.hv i j)
    have e₁ : outgoing (Circuit.weights g) Y i ≤
        a i*outgoing (Circuit.weights g) X i+b i*outgoing (Circuit.weights g) R i := by
      apply e.trans
      simp only [outgoing,Finset.mul_sum,← Finset.sum_add_distrib]
      apply le_of_eq
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [r i z,s i z] at e₁
    apply (mul_le_mul_of_nonneg_left e₁ (feed_nonneg g h w i).2).trans
    exact le_of_eq (by ring)
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [dual,Finset.sum_neg_distrib] at tot
  have mix := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (lower i) (feed_nonneg g h w i).1
  have cancel (T : Row) : ∑ i, feed g i*(pre g T-T i) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,feed_sum,pre,mean]
    rw [mul_div_cancel₀ _ pm.ne',sub_self]
  have e : M*F (pre g X) (pre g R) - ∑ i, feed g i*Y i ≤ 0 := by
    have eq : ∑ i, feed g i*(l*(pre g X-X i)+k*(pre g R-R i)) =
        l*(∑ i, feed g i*(pre g X-X i))+k*(∑ i, feed g i*(pre g R-R i)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eq,cancel,cancel] at mix
    simpa only [M,Y,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,feed_sum,
      mul_zero,add_zero] using mix
  apply (div_le_iff₀ pm).mpr
  change _ ≤ (Y 0-_)*M
  unfold M
  unfold M at e
  linarith only [tot,e]

end Fisher
#print axioms Fisher.mean_deriv
#print axioms Fisher.transfer
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
