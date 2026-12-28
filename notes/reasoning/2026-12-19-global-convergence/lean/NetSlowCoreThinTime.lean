import NetSlowCoreThinRate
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



theorem time_bound {f g : ℝ → ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (b : ∀ t, |g t| ≤ L) (i j : ℝ) : |f i-f j| ≤ L*|i-j| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (df t).differentiableAt)
    _ convex_univ (mem_univ _) (mem_univ _)
  intro t _
  rw [(df t).deriv,Real.norm_eq_abs]
  exact b t

theorem thin_time (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (cap : ∀ z ∈ S, mobile z ≤ Q)
    (mem : ∀ t, x t ∈ S) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (i j : ℝ) :
    |Cut.total (x i)-Cut.total (x j)| ≤ thinCost k m Q*|i-j| ∧
    |k 7*x i 5-k 7*x j 5| ≤ k 7*thinCost k m Q*|i-j| ∧
    |x i 6-x j 6| ≤ thinCost k m Q*|i-j|+Q ∧
    |mobile (x i)-mobile (x j)| ≤ 2*thinCost k m Q*|i-j| := by
  have a (t : ℝ) (l : Fin 8) := hasDerivAt_pi.mp (dx t) l
  have r (t) := thin_rates hk hm hs cap (mem t)
  have out : |Cut.total (x i)-Cut.total (x j)| ≤ thinCost k m Q*|i-j| :=
    time_bound (f := fun t => Cut.total (x t)) (fun t => (a t 6).add (a t 7))
      (fun t => (r t).1) i j
  refine ⟨out,?_,?_,?_⟩
  · apply time_bound (f := fun t => k 7*x t 5) (fun t => (a t 5).const_mul (k 7)) _ i j
    intro t
    rw [abs_mul,abs_of_pos (hk 7)]
    exact mul_le_mul_of_nonneg_left (r t).2.1 (hk 7).le
  · have h (t) := (mobile_parts (hs.nonneg _ (mem t)) (cap _ (mem t))).2.2
    unfold Cut.total at out
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp out).1,(abs_le.mp out).2,h i,h j,
      hs.nonneg _ (mem i) 7,hs.nonneg _ (mem j) 7]
  exact time_bound (f := fun t => mobile (x t))
    (fun t => (((a t 0).add (a t 1)).add (a t 2)).add (a t 7))
    (fun t => (r t).2.2.2.2) i j

#print axioms thin_time

end
end GlobalEnvZ.Crossing.Net.SlowCore
