import NetSlowCoreDampedFloor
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


def dampEnergy (k : Nine.Rates) (s r : ℝ) (w : Species) :=
  chain k w + weight3 k*(s*Cut.total w+r*(w 6)^2/2)

def dampLoss (k : Nine.Rates) (m s : ℝ) (w : Species) :=
  loss3 k w + 2*m*chain k w + weight3 k*((w 0+s*k 10)*w 7+s*m*Cut.total w)

set_option maxHeartbeats 1600000 in
theorem damped_peak (eq : velocity k m E R v = 0) (hs : Core k m E R S)
    (hu : u ∈ S) (s r : ℝ) :
    ∃ z ∈ S, dampEnergy k s r (u-v) ≤ dampEnergy k s r (z-v) ∧
      dampLoss k m s (z-v) =
        (response k (z-v)+weight3 k*s)*(k 7*(z-v) 5)+
        weight3 k*r*(z-v) 6*vel k m E R z v 6 := by
  have cont : Continuous (fun z => dampEnergy k s r (z-v)) := by
    unfold dampEnergy chain mobile Cut.total
    fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,mx hu,?_⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => dampEnergy k s r (x t-v)) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have d : HasDerivAt (fun t => x t-v) (vel k m E R z v) 0 := by
    have a := (dx 0).sub_const v
    rw [hx] at a
    simpa only [vel,eq,sub_zero] using a
  have ch := chain_deriv d (by rw [hx])
  have a (i : Fin 8) := hasDerivAt_pi.mp d i
  have f := loc.hasDerivAt_eq_zero (ch.add
    (((((a 6).add (a 7)).const_mul s).add (((a 6).pow 2).const_mul r |>.div_const 2)).const_mul
      (weight3 k)))
  have g : vel k m E R z v 6+vel k m E R z v 7 =
      k 7*(z-v) 5-k 10*(z-v) 7-m*Cut.total (z-v) := by
    simp [vel,velocity,envz_field,Cut.total]
    ring
  simp only [g,hx,Nat.cast_ofNat,Nat.reduceSub,pow_one,weight3] at f
  unfold dampLoss weight3
  linarith only [f]

theorem damp_energy_point (pm : 0 < M) (u : Species) :
    dampEnergy k s r (point5 M u)*M^2 = dampEnergy k (s*M) r u := by
  simp [dampEnergy,point5,chain,mobile,Cut.total]
  field_simp

theorem damp_loss_point (pm : 0 < M) (u : Species) :
    dampLoss k m s (point5 M u)*M^2 = dampLoss k m (s*M) u := by
  simp [dampLoss,point5,chain,mobile,loss3,Cut.total]
  field_simp

#print axioms damped_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
