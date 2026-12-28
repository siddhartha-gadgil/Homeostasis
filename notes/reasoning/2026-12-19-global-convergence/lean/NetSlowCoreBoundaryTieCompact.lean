import NetSlowCoreBoundaryHexGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {X : Type} [MetricSpace X] {K : Set X}

omit [Fintype ι] in
theorem margin (hc : IsCompact K) (w d : ι → X → ℝ) (cw : ∀ i, Continuous (w i))
    (cd : ∀ i, Continuous (d i)) (i : ι)
    (hit : ∀ x ∈ K, (∀ j, w j x ≤ w i x) → d i x < 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K,
      (∀ j, w j x ≤ (1+1/((n:ℝ)+1))*w i x) → d i x < 0 := by
  by_contra! h
  have a : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∃ x ∈ K,
      (∀ j, w j x ≤ (1+1/((m:ℝ)+1))*w i x) ∧ 0 ≤ d i x := by
    intro n
    obtain ⟨m,b,c⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨m,c,b⟩
  choose m ge x mem mx nd using a
  obtain ⟨y,hy,l,s,t⟩ := hc.tendsto_subseq mem
  have u : Tendsto m atTop atTop := tendsto_atTop_mono ge tendsto_id
  have e : Tendsto (fun n => (1:ℝ)+1/((m (l n):ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (u.comp s.tendsto_atTop)).const_add (1:ℝ)
  have g (j) : w j y ≤ w i y := by
    simpa using le_of_tendsto_of_tendsto ((cw j).continuousAt.tendsto.comp t)
      (e.mul ((cw i).continuousAt.tendsto.comp t)) (Eventually.of_forall fun n => mx (l n) j)
  exact (hit _ hy g).not_ge (ge_of_tendsto ((cd i).continuousAt.tendsto.comp t)
    (Eventually.of_forall fun n => nd (l n)))

end Envelope
end Rim
#print axioms Rim.Envelope.margin
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
