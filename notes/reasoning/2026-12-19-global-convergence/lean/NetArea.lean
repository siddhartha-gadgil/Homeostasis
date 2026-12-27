import NetPeak
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor

theorem work {A f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (ha : ∀ t ∈ Icc a b, HasDerivAt A ((g t)^2) t) (c : ℝ) :
    2*c*(f b-f a)-c^2*(b-a) ≤ A b-A a := by
  let B := fun u => A u-2*c*f u+c^2*u
  have h (t) (ht : t ∈ Icc a b) : HasDerivAt B ((g t-c)^2) t := by
    rw [show (g t-c)^2 = (g t)^2-2*c*g t+c^2*1 by ring]
    exact ((ha t ht).sub ((hf t ht).const_mul (2*c))).add ((hasDerivAt_id' t).const_mul (c^2))
  have inc : MonotoneOn B (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(h t (interior_subset ht)).deriv]
    exact sq_nonneg _
  have l := inc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold B at l
  linarith only [l]

theorem spend {A f g : ℝ → ℝ} {a t L ε : ℝ} (ht : 0 ≤ t) (tl : t ≤ L)
    (pl : 0 < L) (pe : 0 < ε) (exc : ε < dist (f (a+t)) (f a))
    (hf : ∀ u ∈ Icc a (a+L), HasDerivAt f (g u) u)
    (ha : ∀ u ∈ Icc a (a+L), HasDerivAt A ((g u)^2) u) :
    ε^2/L ≤ A (a+L)-A a := by
  have sub : Icc a (a+t) ⊆ Icc a (a+L) := Icc_subset_Icc_right (by linarith)
  have h := work (le_add_of_nonneg_right ht)
    (fun u hu => hf u (sub hu)) (fun u hu => ha u (sub hu)) ((f (a+t)-f a)/L)
  have sub' : Icc (a+t) (a+L) ⊆ Icc a (a+L) := Icc_subset_Icc_left (by linarith)
  have tail := work (show a+t ≤ a+L by linarith)
    (fun u hu => hf u (sub' hu)) (fun u hu => ha u (sub' hu)) 0
  rw [Real.dist_eq] at exc
  have sq := pow_le_pow_left₀ pe.le exc.le 2
  rw [sq_abs] at sq
  apply le_trans (div_le_div_of_nonneg_right sq pl.le)
  apply le_trans _ (h.trans (by linarith only [tail] : A (a+t)-A a ≤ A (a+L)-A a))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left tl (sq_nonneg (f (a+t)-f a))]

#print axioms spend
end
end GlobalEnvZ.Crossing.Net
