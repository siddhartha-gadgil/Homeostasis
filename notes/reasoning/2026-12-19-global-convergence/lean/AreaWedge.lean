import AreaBody
import AreaOperators
import DeliveryField
namespace GlobalEnvZ.Area
open Nine Priced.Delivery
noncomputable section

def left : Index → Fin 6 := ![0,0,0,0,1,1,1,2,2,3,5,5,5,5,5]
def right : Index → Fin 6 := ![1,2,3,4,2,3,4,3,4,4,0,1,2,3,4]

def wedge (x y : X) : Space := fun i => x (left i)*y (right i)-x (right i)*y (left i)

def changes (f : X → X) (x y : X) := wedge (f x) y + wedge x (f y)

theorem add (f g : X → X) (x y : X) :
    changes (f+g) x y = changes f x y + changes g x y := by
  ext i
  simp [changes,wedge]
  ring

theorem scale (a : ℝ) (f : X → X) (x y : X) :
    changes (a • f) x y = a • changes f x y := by
  ext i
  simp [changes,wedge]
  ring

def mode : ℕ → X → X
  | 0 => (2000:ℝ) • H
  | 1 => (2000:ℝ) • Q
  | 2 => (2000:ℝ) • U
  | 3 => (2000:ℝ) • P
  | 4 => (20:ℝ) • B 0
  | 5 => (20:ℝ) • B 0 + Z
  | 6 => (20:ℝ) • B 2
  | 7 => (20:ℝ) • B 2 + Z
  | _ => 0

set_option maxHeartbeats 6000000 in
theorem transpose (j : ℕ) (hj : j < 8) (r : Row) (x : Space) :
    lift (image j r) ⬝ᵥ x = 2000*(lift r ⬝ᵥ x) + lift r ⬝ᵥ act j x := by
  interval_cases j <;> simp [lift,image,dotProduct,Fin.sum_univ_succ,act] <;> ring

set_option maxHeartbeats 6000000 in
theorem homogeneous (j : ℕ) (hj : j < 8) (c : ℝ) (x : Space) :
    act j (c • x) = c • act j x := by
  interval_cases j <;> ext i <;> fin_cases i <;> simp [act,-mul_eq_zero] <;> ring

set_option maxHeartbeats 12000000 in
theorem exterior (j : ℕ) (hj : j < 8) (x y : X) :
    act j (wedge x y) = changes (mode j) x y := by
  interval_cases j <;> ext i <;> fin_cases i <;>
    simp [act,changes,wedge,mode,H,Q,U,P,B,Z,vec,left,right,-mul_eq_zero] <;> ring!

#print axioms transpose
#print axioms homogeneous
#print axioms exterior
end
end GlobalEnvZ.Area
