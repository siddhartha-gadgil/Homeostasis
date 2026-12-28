import NetSlowCoreAbundantFinitePhase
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

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

theorem net_cont (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (η : ℝ) :
    ContinuousOn (netCost g v η) (hull x) := by
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have bound := propagate g h w pw (v 0) (v 10) (d := δ) low
  obtain ⟨c,e⟩ := signal_cont g v (v 0) (v 10)
  unfold netCost
  apply continuousOn_finsetSum
  intro i _
  have a := ((continuous_apply i).comp c).continuousOn (s := hull x)
  have r := ((continuous_apply i).comp e).continuousOn (s := hull x)
  have nz : ∀ z ∈ hull x, signal g (v 0) (v 10) z i ≠ 0 :=
    fun z hz => (pδ.trans_le (bound z hz i)).ne'
  exact continuousOn_const.mul ((((a.mul (a.log nz)).sub a).add continuousOn_const).add
    (continuousOn_const.mul ((r.pow 2).div a nz)))

theorem potential_cont (h : System P L q v x) (w : Times q U V) (pw : 1 ≤ P)
    (st : ∀ i, poolDrive q (reference v) 0 i = 0) (η : ℝ) :
    ContinuousOn (potential g v η) (hull x) := by
  obtain ⟨δ,pδ,low⟩ := h.adp_floor pw st
  have nz : ∀ z ∈ hull x, amount v z 0 ≠ 0 := fun z hz => (pδ.trans_le (low z hz)).ne'
  have a := ((continuous_apply 0).comp (amount_cont v)).continuousOn (s := hull x)
  have c := ((continuous_apply 7).comp (amount_cont v)).continuousOn (s := hull x)
  have y : Continuous (fun z => η*amount v z 6) := continuous_const.mul
    ((continuous_apply 6).comp (amount_cont v))
  have r : Continuous (fun z => slope η (amount v z 0) (amount v z 7) (η*amount v z 6)
      (input q (amount v z))) := by
    simp [slope,input,poolDrive,amount]
    fun_prop
  have sc := (((a.mul y.continuousOn).sub ((a.add c).mul (a.log nz))).add a).sub
    ((continuousOn_const (c := η^2/2)).mul ((r.continuousOn.pow 2).div a nz))
  exact (((sc.sub (net_cont g h w pw st η)).sub
    (continuousOn_const.mul (continuous_apply 6).continuousOn)).div_const _)

end Circuit
#print axioms Circuit.potential_cont
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
