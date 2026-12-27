import NetRatioCubeLoadRule
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

def blend (a b c : ℝ) := 1/(1+a)*b+(1-1/(1+a))*c

theorem estimate {l d i n t M o r y a : ℝ} (ha : 0 ≤ a)
    (pt : t ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hy : 0 ≤ y) (le : r+y ≤ 800)
    (hm : 0 < m) (hu : m ≤ M) (ho : 80*M ≤ o)
    (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hi : i ∈ Icc (0:ℝ) 1) (hn : n ∈ Icc (0:ℝ) 1) (v : Vec) :
    let u := move l d m M o r y a v
    0 ≤ -blend a (pairing (priceAt l d i n t v) u) (pairing (last l i n t v) u) -
      M/100000000*(v 5)^2 := by
  have e := rule l d i n t m M o r y a v (priceAt l d i n t v)
  dsimp only at e
  rw [show _ = Limit.priceAt l d i n t v from splice l d i n t v] at e
  exact Excess.combine ha e (inside pt hr hy le hm hu ho hl hd hi hn v)
    (Limit.inside pt hr hy le hm hu ho hl hd hi hn v)

def tailStore (l i n t : ℝ) : Coeff :=
  let q := Limit.tail l
  ⟨0,0,0,(1-i)*q.e,(1-n)*q.f,0,0,t*(1-i)*q.i,t*(1-n)*q.j,t*q.w,0,0,0,0,0⟩

theorem last_sym (l d i n L o : ℝ) (v w : Vec) :
    pairing (last l i n (1/L) (units L v)) (Cube.adjust o d i n w) =
      o*v 0*w 0 + Coupled.work (tailStore l i n (1/L))
      (v 1) (v 2) (v 3) (v 4) (v 5) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  simp [units,last,pairing,Cube.adjust,Coupled.work,tailStore]
  ring

theorem blend_sym (a x : ℝ) (q w : Coeff) (X Y C H V X' Y' C' H' V' : ℝ) :
    blend a (x+Coupled.work q X Y C H V X' Y' C' H' V')
      (x+Coupled.work w X Y C H V X' Y' C' H' V') =
      x+Coupled.work (Excess.mix (1/(1+a)) q w) X Y C H V X' Y' C' H' V' := by
  simp [blend,Excess.mix,Coupled.work]
  ring

#print axioms estimate
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
