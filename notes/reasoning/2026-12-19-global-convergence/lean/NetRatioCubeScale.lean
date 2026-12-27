import NetRatioCubeInside
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

def base (L : ℝ) : Species := ![1,2,5,10,600*L-3,3,200*L-1,1]

def units (L : ℝ) (v : Vec) : Vec := ![v 0,v 1,v 2,v 3,v 4,v 5/L]

def factor (L : ℝ) := (200*L-1)/(200*L)
def damp (L i : ℝ) := 1-factor L*(1-i)

theorem damp_mem {L i : ℝ} (hl : 1 ≤ L) (hi : i ∈ Icc (0:ℝ) 1) :
    damp L i ∈ Icc (0:ℝ) 1 := by
  have a : 0 < 200*L := by linarith
  have f : factor L ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) a.le,
    (div_le_one a).mpr (by linarith)⟩
  unfold damp
  constructor <;> nlinarith [f.1,f.2,hi.1,hi.2]

set_option maxHeartbeats 2200000 in
theorem change_units {L : ℝ} (hl : 1 ≤ L) (l d m o r y : ℝ) (v : Vec) :
    motion l d m (m*L) o (r/L) (y/L) (units L v) =
    Cube.adjust 1 0 (1-factor L) (1-factor L) (Cube.motion (base L) l d m o r y v) := by
  have h : 0 < L := by linarith
  have b : 0 < 200*L-1 := by linarith
  ext j
  fin_cases j <;> norm_num [units,motion,base,Cube.motion,Cube.adjust,factor,show 600*L-3=3*(200*L-1) by ring] <;>
    field_simp [b.ne'] <;> ring_nf
  simp

theorem compose (L o d i n : ℝ) (v : Vec) :
    Cube.adjust 1 0 (1-factor L) (1-factor L) (Cube.adjust o d i n v) =
    Cube.adjust o d (damp L i) (damp L n) v := by
  ext j
  fin_cases j <;> simp [Cube.adjust,damp,mul_assoc]

def rescale (q : Coeff) (l t : ℝ) : Coeff :=
  {q with g := t*q.g, h := t*q.h, i := t*q.i, j := t*q.j, w := t*(t*q.w+(1-t)*((5/2-2*l)/600))}

set_option maxHeartbeats 1500000 in
theorem symmetric (l d i n L o : ℝ) (v w : Vec) :
    pairing (priceAt l d i n (1/L) (units L v)) (Cube.adjust o d i n w) =
      o*v 0*w 0 + Coupled.work (rescale (Cube.sym (weightsAt l d i n) d i n) l (1/L))
      (v 1) (v 2) (v 3) (v 4) (v 5) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  unfold priceAt
  generalize weightsAt l d i n = q
  simp [units,charge,pairing,Cube.adjust,Coupled.work,rescale,Cube.sym]
  ring

#print axioms change_units
#print axioms symmetric
end RatioCube
end
end GlobalEnvZ.Crossing.Net
