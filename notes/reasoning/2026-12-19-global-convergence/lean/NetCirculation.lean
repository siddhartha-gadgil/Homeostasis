import NetArea
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor
variable {z : ℝ → Species}

def speed (k : Nine.Rates) (m : ℝ) (x : Species) := net k x-m*V x

theorem pool_deriv (r : Run k m E R z) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun u => V (z u)) (speed k m (z t)) t := by
  rw [speed,← pooled k m E R]
  exact (hasDerivAt_pi.mp (r.d t ht) 6).add (hasDerivAt_pi.mp (r.d t ht) 7)

theorem blocks (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ L > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, Run k m E R z → ¬ Tendsto z atTop (𝓝 p) →
      ∀ᶠ a in atTop, ∀ A : ℝ → ℝ,
        (∀ t ∈ Icc a (a+L), HasDerivAt A ((speed k m (z t))^2) t) →
        δ ≤ A (a+L)-A a := by
  obtain ⟨T,nt,ε,pe,late⟩ := total_late_samples hk hm he hr hp
  obtain ⟨B,hB⟩ := T.exists_le
  let L := max B 1
  have pl : 0 < L := lt_max_of_lt_right one_pos
  refine ⟨L,pl,ε^2/L,by positivity,?_⟩
  intro z r bad
  filter_upwards [late z (r.nn 0 le_rfl) r.d,eventually_ge_atTop 0] with a ha na
  have ex := mt ha.mpr bad
  push Not at ex
  obtain ⟨t,ht,l⟩ := ex
  exact fun A d => spend (nt t ht) ((hB t ht).trans (le_max_left _ _)) pl pe l
    (fun u hu => pool_deriv r u (na.trans hu.1)) d

#print axioms blocks
end
end GlobalEnvZ.Crossing.Net
