import NetSlowCoreAxisCenterLimit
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



def drainPool (k : Nine.Rates) (x : Species) :=
  (1+Sensor.ratio k/2)*x 0+x 1+(1+3*Critical.τ k)/4*x 2+
  (1+Sensor.ratio k/2+4*Critical.β k)*x 7

def drainWeight (k : Nine.Rates) := 2-k 7/(2*(k 6+k 7))
def drainBind (k : Nine.Rates) := k 5*k 7/(k 6+k 7)
def drainCost (k : Nine.Rates) := 6+Sensor.ratio k
def drainAll (k : Nine.Rates) (x : Species) :=
  drainPool k x + drainWeight k*x 5+2*x 4

structure Drain (k : Nine.Rates) (d : ℝ) : Prop where
  pos : 0 < d
  adp : 4*d ≤ k 0*Sensor.ratio k
  free : 4*d ≤ k 1*Sensor.ratio k
  atp : 4*d ≤ k 4
  off : d ≤ k 10
  cat : 2*d ≤ k 7

theorem drain_max (hs : Core k m E R S) (hu : u ∈ S) (b g : ℝ) :
    ∃ z ∈ S, drainPool k u+b*u 5+g*u 4 ≤ drainPool k z+b*z 5+g*z 4 ∧
      drainPool k (velocity k m E R z)+b*velocity k m E R z 5+g*velocity k m E R z 4 = 0 := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => drainPool k x+b*x 5+g*x 4) by
      unfold drainPool; fun_prop).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => drainPool k (x t)+b*x t 5+g*x t 4) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx]
    exact mx (mem t)
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  have e := loc.hasDerivAt_eq_zero (((((((a 0).const_mul (1+Sensor.ratio k/2)).add (a 1)).add
    ((a 2).const_mul ((1+3*Critical.τ k)/4))).add
    ((a 7).const_mul (1+Sensor.ratio k/2+4*Critical.β k))).add
    ((a 5).const_mul b)).add ((a 4).const_mul g))
  rw [hx] at e
  exact ⟨z,hz,mx hu,e⟩

#print axioms drain_max

end
end GlobalEnvZ.Crossing.Net.SlowCore
