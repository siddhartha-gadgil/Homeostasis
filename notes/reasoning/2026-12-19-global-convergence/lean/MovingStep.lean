import MovingBounds
import DeliveryHigh

namespace GlobalEnvZ.Priced.Moving
open Nine Flow Set Delivery
noncomputable section

def act (j : ℕ) (s J : ℝ) : X → X :=
  match j with
  | 0 => H
  | 1 => Q
  | 2 => P
  | 3 => (s/2) • P + (1-s/2) • U
  | 6 => D
  | 7 => Z
  | _ => drift (if j = 5 then 1 else 0) J 1 0

def stepSize (j : ℕ) : ℝ := if 4 ≤ j ∧ j ≤ 6 then 1/100 else 1

set_option maxHeartbeats 1800000 in
def linear (j : ℕ) (s J : ℝ) (hj : j < 7) : X →ₗ[ℝ] X where
  toFun := act j s J
  map_add' := by
    intro x y
    interval_cases j <;> ext i <;> fin_cases i <;>
      norm_num [act,drift,B,Z,P,U,Q,H,D,vec,-mul_eq_zero] <;> ring!
  map_smul' := by
    intro a x
    interval_cases j <;> ext i <;> fin_cases i <;>
      norm_num [act,drift,B,Z,P,U,Q,H,D,vec,-mul_eq_zero] <;> ring!

namespace Frame
variable (p : Frame) {s J : ℝ} {i : ℕ}

theorem release (h : p.matchCols i = true) (hs : J*s = 2) :
    (if i < p.fixed then 2 else J)*p.point s i 5 = 2*(p.finish i 5:ℝ) := by
  simp [point,blend,lift]
  split
  next hf =>
    rw [p.same h 5 (Or.inr hf)]
    ring
  next hf =>
    have he := List.all_eq_true.mp h 5 (by simp)
    have hz : p.start i 5 = 0 := by simpa [hf] using he
    rw [hz]
    push_cast
    linarith only [congrArg (fun v => v*(p.finish i 5:ℝ)) hs]

set_option maxHeartbeats 3000000 in
theorem identity (h : p.matchCols i = true) (hs : J*s = 2) (j : ℕ) (hj : j < 8) :
    p.goal s i j = p.point s i + stepSize j •
      act j s (if i < p.fixed then 2 else J) (p.point s i) := by
  have e0 := p.same h 0 (Or.inl (by norm_num))
  have e1 := p.same h 1 (Or.inl (by norm_num))
  have e2 := p.same h 2 (Or.inl (by norm_num))
  have e3 := p.same h 3 (Or.inl (by norm_num))
  have e4 := p.same h 4 (Or.inl (by norm_num))
  have r := p.release h hs
  generalize (if i < p.fixed then (2:ℝ) else J) = k₀ at r ⊢
  interval_cases j <;> ext k <;> fin_cases k <;>
    norm_num [goal,stepSize,act,drift,B,Z,P,U,Q,H,D,vec,
      image,point,blend,lift,data,e0,e1,e2,e3,e4,-mul_eq_zero] <;>
    (first | ring1 | (simp [point,blend,lift] at r; linarith only [r]))

#print axioms identity
end Frame
end
end GlobalEnvZ.Priced.Moving
