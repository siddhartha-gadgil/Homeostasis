import NetSlowCoreAbundantFisherPort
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

open PhaseJet.GrowthTest
set_option maxHeartbeats 2000000

theorem linear_input (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (cmp : q 1+q 2 ≤ v 9+q 10) (dd : HasDerivAt (fun s => input q (x s)) G t) :
    let η := timeScale q v
    let σ := shorter q v
    let r := Circuit.speed q v U V (x t) 0
    let D := input q (x t)
    ∃ z ≤ x t 0*D+η*σ*(r*G)-(η-σ)*(r^2+D*r),
      HasDerivAt (fun s => linearCharge g η σ (Circuit.signal g 0 1 (x s))
        (Circuit.rate g v 1 (x s))) z t := by
  intro η σ r D
  obtain ⟨le,hs,pe,ps⟩ := timescale pw h cmp
  obtain ⟨S,T,d,e,_,rows⟩ := routed_chain g h w 0 1
  obtain ⟨a,b,c⟩ := rows t
  obtain ⟨z,l,dz⟩ := linear_charge_bound g pw h.rates w le
    (show η = (v 9+q 10+q 9)⁻¹ from rfl) hs d e a b c
  obtain ⟨i,j⟩ := ports g h w pw 0 1 (fun s => (one_mul _).symm) dd
  have f : Circuit.signal g 0 1 (x t) 0 = x t 0 := by simp [Circuit.signal,scaled,Circuit.read]
  have k : Circuit.rate g v 1 (x t) 0 = r := by simp [Circuit.rate,scaled,r]
  rw [f] at i l
  rw [k] at j l
  refine ⟨z,l.trans ?_,dz⟩
  unfold D
  rw [i,j]
  have pa := (box_positive pw h.rates).1
  change 0 < η at pe
  change 0 < σ at ps
  linarith only [show 0 ≤ q 0*η*σ*(r-drain g (Circuit.rate g v 1 (x t)))^2 by positivity]

theorem positive_input (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (cmp : q 1+q 2 ≤ v 9+q 10)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0)
    (da : HasDerivAt (fun s => amount v (x s) 0) r t)
    (dd : HasDerivAt (fun s => input q (amount v (x s))) G t) :
    let η := timeScale q v
    let σ := shorter q v
    ∃ z ≤ shiftSupply η σ (amount v (x t) 0) r (input q (amount v (x t))) G,
      HasDerivAt (fun s => charge g η σ (Circuit.signal g (v 0) (v 10) (x s))
        (Circuit.rate g v (v 10) (x s))) z t := by
  intro η σ
  obtain ⟨le,hs,pe,ps⟩ := timescale pw h cmp
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have bound := propagate g h w pw (v 0) (v 10) (d := δ) low
  have pos (i) : 0 < Circuit.signal g (v 0) (v 10) (x t) i :=
    pδ.trans_le (bound _ (subset_closure ⟨t,rfl⟩) i)
  obtain ⟨S,T,d,e,_,rows⟩ := routed_chain g h w (v 0) (v 10)
  obtain ⟨a,b,_⟩ := rows t
  obtain ⟨z,l,dz⟩ := charge_bound g pw h.rates w le (show η = (v 9+q 10+q 9)⁻¹ from rfl) hs d e a b pos
  obtain ⟨i,j⟩ := ports g h w pw (v 0) (v 10) (fun s => input_scale st (x s)) dd
  have k : r = Circuit.rate g v (v 10) (x t) 0 := da.unique (d t 0)
  refine ⟨z,l.trans ?_,dz⟩
  rw [i,j,k]
  exact domination (pos 0) (drain_pos g pw h.rates w pos) pe ps (box_positive pw h.rates).1

end Fisher
#print axioms Fisher.linear_input
#print axioms Fisher.positive_input
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
