import NetSlowCoreShiftBalance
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



def regularCorrected (k : Nine.Rates) (m B ε : ℝ) (v u : Species) :=
  let z := u-v
  regularLoss k B z+ε*(-k 10*(z 7)^2+k 8*v 0*(Cut.total z)^2+
    k 8*u 6*z 0*Cut.total z-(k 8*v 0+k 9+k 10+2*m)*Cut.total z*z 7)

def regularEnergy (k : Nine.Rates) (l ε L : ℝ) (v : Species) (F : Species → ℝ) (u : Species) :=
  regularBase k l v (u-v)+L*F u-ε*(Cut.total (u-v)*(u-v) 7)

set_option maxHeartbeats 2600000 in
theorem regular_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hv : v ∈ pool E R)
    (eq : velocity k m E R v = 0) (hs : Core k m E R S)
    (pl : 0 < l) (la : 3*l ≤ v 0) (pL : 0 < L)
    (slow : L*212*(speed k E R)^2 < d/2)
    (test : ∀ u ∈ S, OutputRange l B v (u-v) ∧
        (regularWork k l v (u-v)-ε*(u-v) 7)^2 ≤ L*d*deviation (u-v) ∧
        d*deviation (u-v) ≤ regularCorrected k m B ε v u) : S.Subsingleton := by
  obtain ⟨F,cf,df⟩ := transfer_storage hk hm hv (by rw [eq]; rfl)
  apply strict_core (v := v) (G := regularEnergy k l ε L v F) hs
  · intro u hu
    have py := (test u hu).1.1.1
    have ps := (test u hu).1.2.1
    have pp := add_pos_of_nonneg_of_pos (hv.1 6) pl
    have c := cf.continuous
    apply ContinuousAt.continuousWithinAt
    unfold regularEnergy regularBase chain regularStore entropy mobile Cut.total
    fun_prop (disch := first | exact py.ne' | exact ps.ne' | exact pp.ne' | norm_num)
  intro u hu ne x hx dx
  obtain ⟨box,bound,loss⟩ := test u hu
  have poolu : u ∈ pool E R := ⟨hs.nonneg u hu,hs.totals u hu⟩
  have dz : HasDerivAt (fun r => x r-v) (velocity k m E R u) 0 := dx.sub_const v
  have dv : vel k m E R u v = velocity k m E R u := by simp [vel,eq]
  obtain ⟨b,dd,bd⟩ := regular_balance hk hm pl la (hv.1 6) (hs.nonneg u hu 0) box
    (x := fun r => x r-v) (t := 0) (by rw [dv]; exact dz) (by rw [hx])
  have f : HasDerivAt (fun r => F (x r)) (rate k m E R F u) 0 := by
    have e := ((cf.differentiable (by decide)) (x 0)).hasFDerivAt.comp_hasDerivAt 0 dx
    rw [hx] at e
    exact e
  have a (i : Fin 8) := hasDerivAt_pi.mp dz i
  have g : HasDerivAt (fun r => Cut.total (x r-v)*(x r-v) 7)
      (twist (u-v) (velocity k m E R u)) 0 := by
    have e := ((a 6).add (a 7)).mul (a 7)
    simp only [Pi.add_apply,hx] at e
    exact e
  refine ⟨_,(dd.add (f.const_mul L)).sub (g.const_mul ε),?_⟩
  have nx : 0 ≤ deviation (u-v) := by unfold deviation; positivity
  have nz (e : deviation (u-v) = 0) : k 7*(u-v) 5 ≠ 0 :=
    mul_ne_zero (hk 7).ne' (fun h => ne (deviation_zero poolu hv e h))
  have neg := absorb_input nx pL nz bound slow
  have r := mul_le_mul_of_nonneg_left (demand_bound u v)
    (show 0 ≤ L*53*(speed k E R)^2 by positivity)
  have j : (k 7*(u-v) 5)^2+rate k m E R F u ≤ 53*(speed k E R)^2*demand u v := df u poolu
  unfold regularCorrected at loss
  dsimp only at loss
  rw [twist_eq eq]
  linarith only [loss,neg,r,bd,mul_le_mul_of_nonneg_left j pL.le]

#print axioms regular_core

end
end GlobalEnvZ.Crossing.Net.SlowCore
