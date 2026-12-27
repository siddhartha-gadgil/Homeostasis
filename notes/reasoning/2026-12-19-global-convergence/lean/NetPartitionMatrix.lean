import NetPartitionLow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube
def fixLast (z a : ℝ) (v q : Vec) : Vec :=
  ![v 0,q 1,q 2,q 3,q 4,(1-z)*(a*v 5)+z*q 5]


def dual (p : Species) (l : ℝ) : Vec :=
  let u := Wide.left p l
  ![u 0,u 1,u 2,X p/p 7*(p 0*(p 4+p 5)/amount p),
    X p/p 7*(p 0*(p 6+p 7)/amount p),u 5]

def weightsAt (p : Species) (l d i n : ℝ) :=
  retune (RatioCube.seed l d i) (nullDir p) (dual p l) d i n

def last (l i n z : ℝ) (v : Vec) := RatioCube.Load.last l i n z v

def fee (p : Species) (l d i n z : ℝ) (v : Vec) : Vec :=
  fixLast z (dual p l 5/nullDir p 5) v (charge (weightsAt p l d i n) d i n v)

def splice (t : ℝ) (u w : Vec) : Vec :=
  ![u 0,u 1,u 2,t*u 3+(1-t)*w 3,t*u 4+(1-t)*w 4,t*u 5+(1-t)*w 5]

def priceAt (p : Species) (t l d i n z : ℝ) (v : Vec) :=
  splice t (fee p l d i n z v) (last l i n z v)

def loss (p : Species) (t l d i n z m M o r y : ℝ) (v : Vec) :=
  -pairing (priceAt p t l d i n z v) (motion p t l d m M o r y v) -
    M/100000000*(v 5)^2

def valid (p : Species) (t l d i n z m M o r y : ℝ) :=
  ∀ v, 0 ≤ loss p t l d i n z m M o r y v

theorem splice_one (u w : Vec) : splice 1 u w = u := by
  ext j; fin_cases j <;> simp [splice]

theorem one (p : Species) (l d i n z : ℝ) (v : Vec) :
    priceAt p 1 l d i n z v = fee p l d i n z v := by
  exact splice_one (fee p l d i n z v) (last l i n z v)

theorem matched {v u : Vec} (hv : v 5 ≠ 0) (he : v 0 = u 0) (q : Coeff) (d i n z : ℝ) :
    fixLast z (u 5/v 5) v (charge (retune q v u d i n) d i n v) = tilt u d := by
  rw [Cube.fits q d i n hv he]
  ext j; fin_cases j <;> simp [fixLast,tilt,he,div_mul_cancel₀ _ hv]
  ring

theorem match_edge (hp : ∀ j, 0 < p j) (l d i n z : ℝ) :
    fee p l d i n z (nullDir p) = tilt (dual p l) d :=
  matched (v := nullDir p) (u := dual p l) (neg_ne_zero.mpr (add_pos (hp 4) (hp 5)).ne')
    rfl (RatioCube.seed l d i) d i n z

theorem fix_add (a z b : ℝ) (v u f g : Vec) :
    fixLast z a (v+b • u) (f+b • g) =
    fixLast z a v f+b • fixLast z a u g := by
  ext j; fin_cases j <;> simp [fixLast]
  ring

theorem add_fix (q : Coeff) (a d i n z b : ℝ) (v u : Vec) :
    fixLast z a (v+b • u) (charge q d i n (v+b • u)) =
    fixLast z a v (charge q d i n v)+b • fixLast z a u (charge q d i n u) := by
  rw [linear_fee]
  exact fix_add a z b v u (charge q d i n v) (charge q d i n u)

theorem add_fee (p : Species) (l d i n z b : ℝ) (v u : Vec) :
    fee p l d i n z (v+b • u) = fee p l d i n z v+b • fee p l d i n z u :=
  add_fix (weightsAt p l d i n) (dual p l 5/nullDir p 5) d i n z b v u

#print axioms match_edge
end Partition
end
end GlobalEnvZ.Crossing.Net
