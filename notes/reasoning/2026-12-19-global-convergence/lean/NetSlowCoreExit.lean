import NetSlowCoreSplit
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open Critical.Cut
theorem exit_small {hi ε : ℝ} (hk : ∀ i, 0 < k i) (phi : 0 < hi) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        j 8*E ≤ hi → j 7 < δ → ¬ ClassGlobal j m E R →
        j 6+j 7+m ≤ ε ∧ j 5*E ≤ ε ∧ poolSize k hi*max m (j 5*E) ≤ j 7 := by
  let L := ε/2
  let B := L
  let P := poolSize k hi
  let U := cutoff k L
  have pl : 0 < L := by unfold L; positivity
  have pb : 0 < B := pl
  have pp : 0 < P := (growth_pools hk phi).1
  have pu : 0 < U := positive hk pl
  refine ⟨min (min P (P*B)) (min U (U/hi)),by positivity,?_⟩
  intro j hj eq E R m he hr hm hy cap small fail
  obtain ⟨⟨s,t⟩,u,v⟩ := (by simpa only [lt_min_iff] using small :
    (j 7 < P ∧ j 7 < P*B) ∧ j 7 < U ∧ j 7 < U/hi)
  have q : P*min 1 (max m (j 5*E)) ≤ j 7 := by
    by_contra! a
    exact fail ((growth_pools hk phi).2 j hj eq E R m he hr hm hy cap a)
  have l : max m (j 5*E) < 1 := by
    by_contra! a
    rw [min_eq_left a,mul_one] at q
    exact s.not_ge q
  rw [min_eq_right l.le] at q

  have lt : max m (j 5*E) < B := lt_of_mul_lt_mul_left (q.trans_lt t) pp.le
  obtain ⟨ml,bl⟩ := max_lt_iff.mp lt
  have ce : cutoff j L = U := by rw [← cutoff_eq hj,eq,cutoff_eq hk]
  rw [← ce] at u v
  obtain ⟨exit,_⟩ := missing_exit hj he hr hm hy pl phi cap u v fail
  unfold B L at ml bl
  unfold L at exit
  exact ⟨by linarith only [ml,exit],by linarith only [bl,pe],q⟩

#print axioms exit_small
end
end GlobalEnvZ.Crossing.Net.SlowCore
