import NetSlowCoreBoundaryTriODE
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer

theorem moves : varies (fun x => x 5) := by
  apply test
  intro k m E R c hk hm
  let b := k 1/k 0
  let f := b*k 3/k 2
  let C := solve b f (source k m E R c)
  let Q := (k 7+m)*c-m*R
  have hb : 0 < b := div_pos (hk 1) (hk 0)
  have hf : 0 < f := div_pos (mul_pos hb (hk 3)) (hk 2)
  have hp : ∀ i, 0 < diag k i := by
    intro i
    fin_cases i
    · exact div_pos one_pos (hk 0)
    · exact div_pos hb (hk 2)
    · exact div_pos hf (hk 4)
  have cont : Continuous (cum k) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [cum] <;> fun_prop
  refine ⟨_,storage_cont b f m Q (diag k) C (cum k) cont,?_⟩
  intro z t d hc dc
  obtain ⟨o,e⟩ := sensor_eq hk hc dc
  refine storage_bound (C := C) hb hf hp hm (cum_deriv k d) (hasDerivAt_pi.mp d 4) ?_ o
  rw [show act b f C = source k m E R c from inverse hb hf _]
  exact e

open Sensor
variable {z : ℝ → Species}

theorem limit (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) (start : Sensor.admissible m E R (z 0))
    (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    {y : ℝ} (lim : Tendsto (fun t => z t 5) atTop (𝓝 y)) :
    Tendsto z atTop (𝓝 p) ∧ y = p 5 := by
  have l : Tendsto z atTop (𝓝 p) := by
    by_contra bad
    exact no_flat ⟨⟨hk,hm,he,hr⟩,hy,hp,tp,start,dz,bad⟩ _ (continuous_apply 5) moves lim
  exact ⟨l,tendsto_nhds_unique lim ((continuous_apply 5).continuousAt.tendsto.comp l)⟩

end Transfer
#print axioms Transfer.moves
#print axioms Transfer.limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
