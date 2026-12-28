import NetSlowCoreAxisFloorUniform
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



theorem pulse_rows (hp : Growth.PositiveSteady k m E R v) (u : Species) :
    let L := netTransfer k u-netTransfer k v
    velocity k m E R u 3 = k 4*(u-v) 2-m*(u-v) 3-L ∧
    velocity k m E R u 4 = k 10*(u-v) 7-m*(u-v) 4-L ∧
    velocity k m E R u 5 = L-(k 7+m)*(u-v) 5 := by
  have a := hp.2 3
  have b := hp.2 4
  have c := hp.2 5
  simp [velocity,envz_field,netTransfer] at a b c ⊢
  constructor
  · linarith only [a]
  constructor
  · linarith only [b]
  linarith only [c]

theorem pulse_peak (hs : Core k m E R S) (hu : u ∈ S) (v : Species) :
    ∃ z ∈ S, (∀ x ∈ S, |netTransfer k x-netTransfer k v| ≤ |netTransfer k z-netTransfer k v|) ∧
      k 5*z 4*velocity k m E R z 3+k 5*z 3*velocity k m E R z 4-k 6*velocity k m E R z 5 = 0 := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x => |netTransfer k x-netTransfer k v|) by unfold netTransfer; fun_prop).continuousOn
  refine ⟨z,hz,fun x h => mx h,?_⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg (netTransfer k z-netTransfer k v)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*(netTransfer k (x t)-netTransfer k v)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*(netTransfer k z-netTransfer k v) = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (mx (mem t))
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  have der := (((a 3).const_mul (k 5)).mul (a 4)).sub ((a 5).const_mul (k 6))
  have e := loc.hasDerivAt_eq_zero ((der.sub_const (netTransfer k v)).const_mul c)
  rw [hx] at e
  linarith only [(mul_eq_zero.mp e).resolve_left nz]

#print axioms pulse_rows
#print axioms pulse_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
