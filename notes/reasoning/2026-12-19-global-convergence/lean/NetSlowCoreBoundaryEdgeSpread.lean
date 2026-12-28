import NetSlowCoreBoundaryBaseMean
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

variable {D : Set Robust.Params}
def deviation (i : Fin 8) (a : ℝ) (y : Species) := (y i-a)^2

theorem edge_spread (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, ∃ e > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species}
      {z : ℝ → Species} {S : Set Species}, (k,m,E,R) ∈ D → Failure k m E R p z →
      Edge k m E R p S → ∀ q : Model k E R (region m E R), ∀ x ∈ S, ∀ i a,
      e ≤ deviation i a x + ∑ t ∈ T, deviation i a (q.move t x) := by
  obtain ⟨T,_,e,pe,test⟩ := Eight.uniform_readings hc hv
  refine ⟨T,e^2/2,by positivity,?_⟩
  intro k m E R p z S hd fail h q x hx i a
  let y := fun s => q.move s x
  have d := physical q fail.par.2.1 h.minimal.1 hx
  have mem (s) : y s ∈ S := (d s).1
  have j := h.minimal.1.1
  have start : admissible m E R (y 0) :=
    allowed (k := k) ⟨j.nonneg _ (mem 0),j.totals _ (mem 0)⟩ (fun eq => h.stock eq _ (mem 0))
  have late := test hd fail.super fail.pos fail.total start (fun t _ => (d t).2)
  have miss : ¬Tendsto y atTop (𝓝 p) := fun l =>
    h.out (j.compact.isClosed.mem_of_tendsto l (Eventually.of_forall mem))
  have recu := Area.recurrent h.minimal h.near mem (fun t => (d t).2) x hx
  let A := {v : Species | e^2/2 ≤ deviation i a v + ∑ t ∈ T, deviation i a (q.move t v)}
  have cl : IsClosed A := by
    apply isClosed_le continuous_const
    have c : Continuous (deviation i a) := by unfold deviation; fun_prop
    exact c.add (continuous_finsetSum T fun t _ => c.comp
      (q.move_regular.continuous.comp (f := fun v => (t,v)) (continuous_const.prodMk continuous_id)))
  apply cl.mem_of_mapClusterPt recu
  filter_upwards [late] with b hb
  have l := mt (hb i).mpr miss
  push Not at l
  obtain ⟨t,ht,lt⟩ := l
  change dist (q.move (b+t) x i) (y b i) > e at lt
  rw [add_comm b t,q.move_add,Real.dist_eq] at lt
  have sq : e^2 < (q.move t (y b) i-y b i)^2 := by
    rw [← sq_abs (q.move t (y b) i-y b i)]
    exact pow_lt_pow_left₀ lt pe.le (by decide)
  have u : deviation i a (q.move t (y b)) ≤ ∑ s ∈ T, deviation i a (q.move s (y b)) :=
    Finset.single_le_sum (f := fun s => deviation i a (q.move s (y b))) (fun _ _ => sq_nonneg _) ht
  change e^2/2 ≤ deviation i a (y b) + ∑ s ∈ T, deviation i a (q.move s (y b))
  apply le_trans _ (add_le_add le_rfl u)
  unfold deviation
  linarith only [sq,sq_nonneg (q.move t (y b) i+y b i-2*a)]

end Rim
#print axioms Rim.edge_spread
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
