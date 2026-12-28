import NetSlowCorePoolTransfer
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


def six (w : Species) : Fin 6 → ℝ :=
  ![w 7,w 0+w 7,w 0+w 7+w 1,mobile w,w 6+w 7,w 6]

theorem six_peak (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) :
    ∃ z ∈ S, ∃ i, six (vel k m E R z v) i = 0 ∧
      ∀ w ∈ S, ∀ a, |six (w-v) a| ≤ |six (z-v) i| := by
  have cont (i : Fin 6) : Continuous (fun w : Species => |six (w-v) i|) := by
    fin_cases i <;> simp [six,mobile] <;> fun_prop
  choose y hy my using fun i => hs.compact.exists_isMaxOn ⟨u,hu⟩ (cont i).continuousOn
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ (fun i => |six (y i-v) i|)
    Finset.univ_nonempty
  let z := y i
  have hz : z ∈ S := hy _
  have bd (w) (hw : w ∈ S) (a) : |six (w-v) a| ≤ |six (z-v) i| :=
    (my a hw).trans (mx a (Finset.mem_univ _))
  refine ⟨z,hz,i,?_,bd⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg (six (z-v) i)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*six (x t-v) i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*six (z-v) i = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (bd _ (mem t) i)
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
  have e := loc.hasDerivAt_eq_zero ((der i).const_mul c)
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left nz

#print axioms six_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
