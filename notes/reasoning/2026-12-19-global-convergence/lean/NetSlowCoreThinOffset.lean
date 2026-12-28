import NetSlowCoreThinNecessary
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


def offsetSix (s : ℝ) (z : Species) (i : Fin 6) := six z i-s*six z 4

theorem offset_coordinate (s : ℝ) (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (i : Fin 6) :
    ∃ z ∈ S, offsetSix s (vel k m E R z v) i = 0 ∧
      ∀ w ∈ S, |offsetSix s (w-v) i| ≤ |offsetSix s (z-v) i| := by
  have cont : Continuous (fun w : Species => |offsetSix s (w-v) i|) := by
    fin_cases i <;> simp [offsetSix,six,mobile] <;> fun_prop
  obtain ⟨z,hz,bd⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,?_,fun _ hw => bd hw⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg (offsetSix s (z-v) i)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*offsetSix s (x t-v) i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*offsetSix s (z-v) i = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (bd (mem t))
  have a (l : Fin 8) := hasDerivAt_pi.mp ((dx 0).sub_const v) l
  have der (l : Fin 6) : HasDerivAt (fun t => six (x t-v) l)
      (six (velocity k m E R (x 0)) l) 0 := by
    fin_cases l
    · exact a 7
    · exact (a 0).add (a 7)
    · exact ((a 0).add (a 7)).add (a 1)
    · exact (((a 0).add (a 1)).add (a 2)).add (a 7)
    · exact (a 6).add (a 7)
    · exact a 6
  have e := loc.hasDerivAt_eq_zero (((der i).sub ((der 4).const_mul s)).const_mul c)
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left nz

#print axioms offset_coordinate

end
end GlobalEnvZ.Crossing.Net.SlowCore
