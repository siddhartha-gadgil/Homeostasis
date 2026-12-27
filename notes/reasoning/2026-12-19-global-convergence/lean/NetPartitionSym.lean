import NetPartitionMatrix
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def rescale (q : Coeff) (c z : ℝ) : Coeff :=
  {q with g := z*q.g, h := z*q.h, i := z*q.i, j := z*q.j, w := z*(z*q.w+(1-z)*c)}

def store (p : Species) (l d i n L t : ℝ) :=
  Excess.mix t (rescale (Cube.sym (weightsAt p l d i n) d i n)
    (dual p l 5/nullDir p 5) (1/L)) (RatioCube.Load.tailStore l i n (1/L))

def work (q : Coeff) (v w : Vec) :=
  Coupled.work q (v 1) (v 2) (v 3) (v 4) (v 5) (w 1) (w 2) (w 3) (w 4) (w 5)

theorem base_sym (q : Coeff) (c d i n L o : ℝ) (v w : Vec) :
    pairing (fixLast (1/L) c (RatioCube.units L v) (charge q d i n (RatioCube.units L v)))
      (Cube.adjust o d i n w) =
    o*v 0*w 0 + work (rescale (Cube.sym q d i n) c (1/L)) v w := by
  simp [RatioCube.units,fixLast,charge,pairing,Cube.adjust,work,Coupled.work,rescale,Cube.sym]
  ring

theorem splice_work (t l i n z : ℝ) (v q w : Vec) (h : q 0 = v 0) :
    pairing (splice t q (last l i n z v)) (trim t w) =
    t*pairing q w+(1-t)*pairing (last l i n z v) w := by
  simp [pairing,splice,last,RatioCube.Load.last,trim,h]
  ring

theorem work_mix (t a : ℝ) (q f : Coeff) (v w : Vec) :
    t*(a+work q v w)+(1-t)*(a+work f v w) =
    a+work (Excess.mix t q f) v w := by
  simp [work,Excess.mix,Coupled.work]
  ring

theorem symmetric (p : Species) (t l d i n L o : ℝ) (v w : Vec) :
    pairing (priceAt p t l d i n (1/L) (RatioCube.units L v))
      (trim t (Cube.adjust o d i n w)) =
    o*v 0*w 0 + work (store p l d i n L t) v w := by
  unfold priceAt store
  rw [splice_work t l i n (1/L) (RatioCube.units L v) (fee p l d i n (1/L) (RatioCube.units L v)) (Cube.adjust o d i n w) rfl]
  unfold fee
  rw [base_sym]
  unfold last
  rw [RatioCube.Load.last_sym]
  exact work_mix t (o*v 0*w 0) (rescale (Cube.sym (weightsAt p l d i n) d i n)
    (dual p l 5/nullDir p 5) (1/L)) (RatioCube.Load.tailStore l i n (1/L)) v w

#print axioms symmetric
end Partition
end
end GlobalEnvZ.Crossing.Net
