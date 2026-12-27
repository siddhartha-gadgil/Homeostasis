import DeliveryRule

namespace GlobalEnvZ.Priced.Delivery
open Nine Set
noncomputable section

def B (L : ℝ) (x : X) : X :=
  vec (x 1-x 0+2*x 3-L*x 0) (x 0+x 2-2*x 1) (x 1-2*x 2) (L*x 0-2*x 3) (x 3) 0
def Z (x : X) := vec 0 (x 5) 0 0 (-x 5) (-x 5)
def P (x : X) := vec 0 0 0 0 0 (-x 0-x 1-x 2-x 3-x 5)
def U (x : X) := vec 0 0 0 0 0 (-x 5)
def Q (x : X) := vec 0 0 0 0 0 (x 4-x 5)
def H (x : X) := vec (x 3+x 4) 0 0 (-x 3-x 4) 0 0
def D (x : X) := vec (-3*x 0) (-2*x 1) (-2*x 2) (x 0-2*x 3) (-2*x 4) (-2*x 5)

def Rule.field (r : Rule) (L : ℝ) : X → X :=
  (r.d:ℝ) • B L + (r.j:ℝ) • Z + (r.g:ℝ) • P + (r.i:ℝ) • U +
    (r.q:ℝ) • Q + (r.h:ℝ) • H + (r.e:ℝ) • D

set_option maxHeartbeats 800000 in
def Rule.map (r : Rule) (L : ℝ) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := r.field L
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [field,B,Z,P,U,Q,H,D,vec,-mul_eq_zero] <;> ring!
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [field,B,Z,P,U,Q,H,D,vec,-mul_eq_zero] <;> ring! }

def Rule.euler (r : Rule) (L : ℝ) := ContinuousLinearMap.id ℝ X + (1/100:ℝ) • r.map L

set_option maxHeartbeats 800000 in
theorem Rule.identity (r : Rule) (L : ℝ) (v : Row) :
    r.euler L (lift v) = (1-L) • ((100:ℝ)⁻¹ • lift (r.image false v)) +
      L • ((100:ℝ)⁻¹ • lift (r.image true v)) := by
  change lift v+(1/100:ℝ) • r.field L (lift v) = _
  ext i
  fin_cases i <;> simp [field,B,Z,P,U,Q,H,D,vec,lift,image] <;> ring

variable {L : ℝ}
theorem Family.body (p : Family) (h : L ∈ Icc (0:ℝ) 1) :
    Flow.Body (p.data.ball L) := p.data.full L p.ok h p.pos p.axes

theorem Family.safe (p : Family) (h : L ∈ Icc (0:ℝ) 1) {r : Rule} (hr : Checked p.data r) :
    Flow.Safe (p.data.ball L) (r.field L) := by
  refine ⟨1/100,by norm_num,?_⟩
  exact p.data.preserve_pair L p.ok h (p.body h) (m := 100) (by norm_num)
    r.image hr _ (r.identity L)

#print axioms Family.safe
end
end GlobalEnvZ.Priced.Delivery
