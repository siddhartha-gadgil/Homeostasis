import NetSlowCoreSensorPeak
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


def node (z : Species) : Fin 4 → ℝ := ![0,-z 3-z 5,-z 3,z 4-z 3]

theorem node_extreme (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) :
    ∃ z ∈ S, ∃ i j : Fin 4, node (vel k m E R z v) i = node (vel k m E R z v) j ∧
      ∀ w ∈ S, ∀ a b, node (w-v) a-node (w-v) b ≤ node (z-v) i-node (z-v) j := by
  let f (p : Fin 4 × Fin 4) (z : Species) := node (z-v) p.1-node (z-v) p.2
  have cont (i : Fin 4) : Continuous (fun w : Species => node (w-v) i) := by
    fin_cases i <;> simp [node] <;> fun_prop
  choose y hy my using fun (p : Fin 4 × Fin 4) => hs.compact.exists_isMaxOn ⟨u,hu⟩
    ((cont p.1).sub (cont p.2)).continuousOn
  obtain ⟨⟨i,j⟩,_,mx⟩ := Finset.exists_max_image Finset.univ (fun p => f p (y p))
    Finset.univ_nonempty
  let z := y (i,j)
  have hz : z ∈ S := hy _
  have bd (w) (hw : w ∈ S) (a b) : f (a,b) w ≤ f (i,j) z :=
    (my (a,b) hw).trans (mx (a,b) (Finset.mem_univ _))
  refine ⟨z,hz,i,j,?_,bd⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => f (i,j) (x t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx]
    exact bd _ (mem t) i j
  have a (l : Fin 8) := hasDerivAt_pi.mp ((dx 0).sub_const v) l
  have der (l : Fin 4) : HasDerivAt (fun t => node (x t-v) l)
      (node (velocity k m E R (x 0)) l) 0 := by
    fin_cases l
    · exact hasDerivAt_const _ _
    · exact (a 3).neg.sub (a 5)
    · exact (a 3).neg
    · exact (a 4).sub (a 3)
  have e := loc.hasDerivAt_eq_zero ((der i).sub (der j))
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact sub_eq_zero.mp e

#print axioms node_extreme

end
end GlobalEnvZ.Crossing.Net.SlowCore
