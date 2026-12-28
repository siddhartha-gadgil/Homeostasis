import NetSlowCoreAxisDrainDrift
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



theorem drain_bind_pos (hk : ∀ i, 0 < k i) : 0 < drainBind k :=
  div_pos (mul_pos (hk 5) (hk 7)) (add_pos (hk 6) (hk 7))

theorem drain_cost (hk : ∀ i, 0 < k i) : 1 ≤ drainCost k := by
  unfold drainCost
  linarith only [(Critical.coeff hk).1]

theorem drain_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hs : Core k m E R S) (hu : u ∈ S) (low : 16*R ≤ Growth.Y k)
    (e : d*H = m*(E+2*R)) (large : 2*H ≤ E) :
    ∃ r : ℝ, 0 ≤ r ∧ drainBind k*E*r ≤ 4*(d*H) ∧ u 0+2*u 4 ≤ drainCost k*H+2*r := by
  obtain ⟨z,hz,b,eq⟩ := drain_max hs hu (drainWeight k) 2
  change drainAll k (velocity k m E R z) = 0 at eq
  have n := hs.nonneg z hz
  have a := drain_full hk hm hd hs hz low
  rw [eq,zero_add,← e] at a
  have p := drain_bind_pos hk
  have q := mul_nonneg (mul_nonneg p.le (n 3)) (n 4)
  have t : mobile z+z 5 ≤ H := by
    apply le_of_mul_le_mul_left _ hd.pos
    linarith only [q,a]
  have l : E ≤ 2*z 3 := by
    have r : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    unfold mobile at t
    linarith only [t,r,large]
  have s : 0 ≤ mobile z+z 5 := by unfold mobile; linarith only [n 0,n 1,n 2,n 7,n 5]
  refine ⟨z 4,n 4,?_,?_⟩
  · linarith only [a,mul_nonneg hd.pos.le s,mul_le_mul_of_nonneg_left l (mul_nonneg p.le (n 4))]
  have x := drain_bounds hk (hs.nonneg u hu)
  change drainAll k u ≤ drainAll k z at b
  linarith only [b,x.1,x.2.2.1,(drain_bounds hk n).2.2.2,
    mul_le_mul_of_nonneg_left t (zero_le_one.trans (drain_cost hk))]

#print axioms drain_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
