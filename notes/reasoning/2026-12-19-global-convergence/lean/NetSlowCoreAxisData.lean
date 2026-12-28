import NetSlowCoreAxisLogUniform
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}

structure InteriorData (k : Nine.Rates) (m E R θ c M : ℝ) (v : Species) (S : Set Species) : Prop where
  pos : ∀ i, 0 < k i
  growth : 0 ≤ m
  core : Core k m E R S
  steady : Growth.PositiveSteady k m E R v
  totals : envzCons v = ![E,R]
  output : v 6 = θ*Growth.Y k
  low : 0 < θ
  high : θ < 1
  size : 0 < M
  scale : |c| *M = 1
  bound : ∀ z ∈ S, ∀ j, |row k θ (z-v) j| ≤ Center.weight θ j*M

variable (st : InteriorData k m E R θ c M v S)
include st

theorem InteriorData.norm (hu : u ∈ S) (i : Copy.Row) :
    |c*row k θ (u-v) i| ≤ Center.weight θ i := by
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (st.bound u hu i) (abs_nonneg c)).trans
  rw [mul_left_comm,st.scale,mul_one]

theorem InteriorData.eqn (hu : u ∈ S) (i : Copy.Row) :
    let f := Center.deficit k θ c v u
    Center.speed k θ c m E R u i = Center.field k θ 0 0 f i +
      Center.push k c v u + m*(Center.weight θ i-f i) +
      if i = 5 then k 5*u 4*(f 3-f 5)+k 5*v 3*(1-θ+f 4-f 5) else 0 :=
  Center.speed_eq st.pos v u st.steady.2
    (by rw [map_sub,st.core.totals u hu,st.totals,sub_self]) st.output i

theorem InteriorData.pools (hu : u ∈ S) :
    |Cut.total (u-v)| ≤ 2*M/(1-θ) ∧ |mobile (u-v)| ≤ 2*M/(1-θ) :=
  center_pools (u-v) (by rw [map_sub,st.core.totals u hu,st.totals,sub_self])
    st.high.le st.high st.size.le (st.bound u hu)

#print axioms InteriorData.norm
#print axioms InteriorData.eqn
#print axioms InteriorData.pools
end
end GlobalEnvZ.Crossing.Net.SlowCore
