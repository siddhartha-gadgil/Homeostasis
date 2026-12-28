import NetSlowCoreAbundantFisherPositive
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

variable {X R : Species → Row}

theorem reserve_cont (h : ∀ i, ContinuousOn (fun z => X z i) S) :
    ContinuousOn (fun z => reserve g (X z)) S := by
  unfold reserve mean
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  exact fun i _ => continuousOn_const.mul (h i)

theorem charge_cont (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    (c : Continuous X) (d : Continuous R) (p : ∀ z ∈ S, ∀ i, 0 < X z i) (η σ : ℝ) :
    ContinuousOn (fun z => charge g η σ (X z) (R z)) S := by
  have a (i) : ContinuousOn (fun z => X z i) S := ((continuous_apply i).comp c).continuousOn
  have b (i) : ContinuousOn (fun z => R z i) S := ((continuous_apply i).comp d).continuousOn
  have nz (i) : ∀ z ∈ S, X z i ≠ 0 := fun z hz => (p z hz i).ne'
  have e (i) : ContinuousOn (fun z => entropy (X z i)) S :=
    (((a i).mul ((a i).log (nz i))).sub (a i)).add continuousOn_const
  have j (i) : ContinuousOn (fun z => info (X z i) (R z i)) S :=
    ((b i).pow 2).div (a i) (nz i)
  have u : ContinuousOn (fun z => drain g (X z)) S := by unfold drain mean; fun_prop
  have r : ContinuousOn (fun z => drain g (R z)) S := by unfold drain mean; fun_prop
  have l : ContinuousOn (fun z => pre g (X z)) S := by unfold pre mean; fun_prop
  have n : ∀ z ∈ S, drain g (X z) ≠ 0 := fun z hz => (drain_pos g pw h w (p z hz)).ne'
  have en : ContinuousOn (fun z => entropy (drain g (X z))) S :=
    ((u.mul (u.log n)).sub u).add continuousOn_const
  have ec : ContinuousOn (fun z => entStore g (X z)) S :=
    (reserve_cont g (X := fun z i => entropy (X z i)) e).add (en.div_const _)
  have ic : ContinuousOn (fun z => infoStore g (X z) (R z)) S :=
    (reserve_cont g (X := fun z i => info (X z i) (R z i)) j).add
      (((r.pow 2).div u n).div_const _)
  have cr : ContinuousOn (fun z => cross (X z 0) (drain g (X z))) S :=
    ((((a 0).sub u).mul ((a 0).log (nz 0))).sub (e 0)).add en
  have ratio := l.div u n
  have pos : ∀ z ∈ S, pre g (X z)/drain g (X z)+2 ≠ 0 := by
    intro z hz
    exact (add_pos (div_pos (pre_pos g pw h w (p z hz)) (drain_pos g pw h w (p z hz)))
      (by norm_num)).ne'
  have ac : ContinuousOn (fun z => adj (speedOf q) (drain g (X z)) (pre g (X z))) S :=
    continuousOn_const.mul (u.mul (((ratio.sub continuousOn_const).pow 2).div
      (ratio.add continuousOn_const) pos))
  exact ((continuousOn_const.mul ec).add (continuousOn_const.mul ic)).sub
    (continuousOn_const.mul (ac.add (continuousOn_const.mul cr)))

end Fisher
#print axioms Fisher.charge_cont
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
