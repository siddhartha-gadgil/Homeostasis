import NetSlowCoreBoundaryWindowMobilePeak
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

theorem central (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    (which : w = smallW ∨ w = largeW) {i : Fin 6} (top : Top k m E R v u w M i) :
    i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by
  have a := direct d b hu top
  have z := d.kin.choose_spec
  have p := mul_nonneg (d.hk 8).le (d.core.nonneg _ hu 0)
  refine ⟨?_,?_,?_⟩ <;> intro hi <;> subst i
  · rcases le_total m q with low|high
    · linarith only [(controlled d b low hu).1,top.1,b.pos,congrArg (M * ·) b.third]
    rcases which with rfl|rfl <;> norm_num [cost,smallW,largeW] at a <;>
      linarith only [a,high,z.phos,d.pq]
  · rcases le_total m q with low|high
    · linarith only [(controlled d b low hu).2,top.1,b.pos,congrArg (M * ·) b.fourth]
    rcases which with rfl|rfl <;> norm_num [cost,smallW,largeW] at a <;>
      linarith only [a,high,z.phos,d.pq,p,d.out]
  rcases which with rfl|rfl <;> norm_num [cost,smallW,largeW] at a <;>
    linarith only [a,d.fast,z.release,d.hm,d.pq]

theorem quick (d : Data k m E R q S v) (hx : x ∈ S) (fast : 3*q ≤ 2*(k 5*v 4)) :
    x = v := by
  by_contra ne
  obtain ⟨M,b,u,hu,i,top⟩ := witness d hx ne (Or.inr (rfl : largeW = largeW))
  obtain ⟨n2,n3,n4⟩ := central d b hu (Or.inr rfl) top
  have a := direct d b hu top
  have z := d.kin.choose_spec
  fin_cases i <;> first | contradiction | norm_num [cost,largeW] at a
  · linarith only [a,fast,ratio_bound d hu,d.hm,z.off,z.phos,d.pq]
  · linarith only [a,d.hm,z.transfer,z.phos,d.pq]
  linarith only [a,d.hm,z.select,d.hk 2]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.quick
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
