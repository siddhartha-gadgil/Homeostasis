import NetSlowCoreBoundaryWindowRows
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

set_option maxHeartbeats 2800000 in
theorem compare (hk : ∀ j, 0 < k j) {g h a y M : ℝ}
    (ph : 0 ≤ h) (pa : 0 ≤ a) (py : 0 ≤ y) {w z : Six} (i : Fin 6)
    (top : s*z i = M*w i) (bound : ∀ j, |s*z j| ≤ M*w j) :
    s*rows k m g h a y z i ≤ M*cost k m g h a y w i := by
  have p (j) := (abs_le.mp (bound j)).2
  have n (j) := (abs_le.mp (bound j)).1
  have up (j l) := mul_le_mul_of_nonneg_left (p j) (hk l).le
  have dn (j l) := mul_le_mul_of_nonneg_left (n j) (hk l).le
  fin_cases i <;> simp [rows,cost] at top ⊢
  · linarith only [up 1 6,mul_le_mul_of_nonneg_left (p 2) ph,dn 5 4,
      congrArg (fun t => (k 6+h+g+m)*t) top]
  · linarith only [up 0 7,dn 5 4,congrArg (fun t => (k 7+m)*t) top]
  · linarith only [up 3 10,dn 5 4,congrArg (fun t => (k 10+m)*t) top]
  · linarith only [mul_le_mul_of_nonneg_left (p 1) pa,
      mul_le_mul_of_nonneg_left (p 2) (add_nonneg (hk 9).le py),
      mul_le_mul_of_nonneg_left (p 4) py,dn 5 4,congrArg (fun t => (a+k 9+y+m)*t) top]
  · linarith only [up 1 1,dn 5 1,up 3 0,dn 2 0,congrArg (fun t => (k 1+k 0+m)*t) top]
  · linarith only [up 1 2,dn 4 2,congrArg (fun t => (k 2+k 3+k 4+m)*t) top]

def Pass (k : Nine.Rates) (m : ℝ) (v u : Species) (w : Six) :=
  ∀ i, ∃ g h a y, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ y ∧ split k u v g h a y ∧ cost k m g h a y w i < 0

end Window
end Rim
#print axioms Rim.Window.compare
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
