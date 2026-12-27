import NetClosedProfileRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition

def potential (a : ℝ) (q : Coeff) (v : Vec) :=
  (a/2)*(v 0*v 0) +
  (q.a/2)*(v 1*v 1) +
  (q.d/2)*(v 2*v 2) +
  (q.e/2)*(v 3*v 3) +
  (q.f/2)*(v 4*v 4) +
  (q.w/2)*(v 5*v 5) +
  q.b*(v 1*v 2) +
  q.g*(v 1*v 5) +
  q.h*(v 2*v 5) +
  q.i*(v 3*v 5) +
  q.j*(v 4*v 5) +
  q.t*(v 1*v 4) +
  q.u*(v 1*v 3) +
  q.v*(v 2*v 3) +
  q.n*(v 2*v 4) +
  q.s*(v 3*v 4)

set_option maxHeartbeats 1800000 in
theorem diff (a : ℝ) (q : Coeff) {g : ℝ → Vec} {v : Vec} (dg : HasDerivAt g v 0) :
    HasDerivAt (fun t => potential a q (g t))
      (a*(g 0 0*v 0)+Partition.work q (g 0) v) 0 := by
  have d (i : Fin 6) := hasDerivAt_pi.mp dg i
  have e := ((((((((((((((((((d 0).mul (d 0)).const_mul (a/2)).add
    (((d 1).mul (d 1)).const_mul (q.a/2))).add
    (((d 2).mul (d 2)).const_mul (q.d/2))).add
    (((d 3).mul (d 3)).const_mul (q.e/2))).add
    (((d 4).mul (d 4)).const_mul (q.f/2))).add
    (((d 5).mul (d 5)).const_mul (q.w/2))).add
    (((d 1).mul (d 2)).const_mul q.b)).add
    (((d 1).mul (d 5)).const_mul q.g)).add
    (((d 2).mul (d 5)).const_mul q.h)).add
    (((d 3).mul (d 5)).const_mul q.i)).add
    (((d 4).mul (d 5)).const_mul q.j)).add
    (((d 1).mul (d 4)).const_mul q.t)).add
    (((d 1).mul (d 3)).const_mul q.u)).add
    (((d 2).mul (d 3)).const_mul q.v)).add
    (((d 2).mul (d 4)).const_mul q.n)).add
    (((d 3).mul (d 4)).const_mul q.s))
  convert e using 1
  · rfl
  unfold Partition.work Coupled.work
  ring

theorem quadratic (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k 0 E R p) (tx : envzCons p = ![E,R])
    (a : ℝ) (q : Coeff)
    (step : ∀ x ∈ pool E R, 0 < x 4 → x ≠ p →
      let z := x-p
      let v := velocity k 0 E R x
      a*(X z*X v)+Partition.work q (coords z) (coords v) < 0) :
    Chemical.Stable k 0 E R p := by
  apply extrema hk he hr hp tx (fun x => potential a q (coords (x-p)))
  · unfold potential coords X Y U V
    simp [X,Y]
    fun_prop
  intro x hx fr ne g hg dg
  let v := velocity k 0 E R x
  have dc : HasDerivAt (fun t => coords (g t-p)) (coords v) 0 := by
    have d (j : Fin 8) := hasDerivAt_pi.mp (dg.sub_const p) j
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (d 0).add (d 7)
    · exact ((d 0).add (d 7)).add (d 1)
    · exact (((d 0).add (d 7)).add (d 1)).add (d 2)
    · exact d 5
    · exact d 7
    · exact (d 6).add (d 7)
  have dd := diff a q dc
  refine ⟨_,?_,dd⟩
  rw [hg]
  exact step x hx fr ne

#print axioms quadratic
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
