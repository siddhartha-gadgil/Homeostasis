import NetSlowCoreAxisTrapUniform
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

def timePoint (t : ℝ) : Species := fun _ => t
def timeSet (T : ℝ) := timePoint '' Icc (-T) T
def onTime (F : ℝ → Copy.Rows) (u : Species) := F (u 0)

theorem time_box {F G : ℝ → Copy.Rows} (pe : 0 ≤ ε)
    (cf : ∀ i, Continuous (fun t => F t i))
    (df : ∀ t ∈ Icc (-T) T, ∀ i, HasDerivAt (fun s => F s i) (G t i) t)
    (flat : ∀ t, t = -T ∨ t = T → ∀ i, G t i = 0)
    (bd : ∀ t ∈ Icc (-T) T, ∀ i, 0 ≤ F t i ∧ F t i ≤ 2)
    (ap : ∀ t ∈ Icc (-T) T, ∀ i, i ≠ 5 → |G t i-Center.field k 1 0 0 (F t) i| ≤ ε) :
    Center.Box k 1 ε (timeSet T) (onTime F) (onTime G) := by
  refine ⟨zero_le_one,le_rfl,pe,isCompact_Icc.image
    (show Continuous timePoint by unfold timePoint; fun_prop),?_,?_,?_,?_⟩
  · intro i
    exact (cf i).comp (continuous_apply 0)
  · rintro _ ⟨t,ht,rfl⟩
    by_cases h : t = -T ∨ t = T
    · refine ⟨fun _ => timePoint t,rfl,fun _ => ⟨t,ht,rfl⟩,?_⟩
      intro i
      change HasDerivAt (fun _ : ℝ => F t i) (G t i) 0
      rw [flat t h i]
      exact hasDerivAt_const _ _
    let y := fun s : ℝ => if t+s ∈ Icc (-T) T then t+s else t
    have y0 : y 0 = t := by simp [y]
    refine ⟨fun s => timePoint (y s),congrArg timePoint y0,?_,?_⟩
    · intro s
      refine ⟨y s,?_,rfl⟩
      unfold y
      split <;> assumption
    intro i
    have r : t ∈ Ioo (-T) T := ⟨ht.1.lt_of_ne (Ne.symm (not_or.mp h).1),
      ht.2.lt_of_ne (not_or.mp h).2⟩
    have a : ∀ᶠ s : ℝ in 𝓝 0, t+s ∈ Icc (-T) T :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Icc_mem_nhds (by simpa using r.1) (by simpa using r.2))
    have dd : HasDerivAt (fun s => F s i) (G t i) (t+0) := by simpa using df t ht i
    have d := dd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
    simp only [mul_one] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [a] with s hs
    change F (y s) i = F (t+s) i
    rw [show y s = t+s by simp only [y,hs,ite_true] ]
  · rintro _ ⟨t,ht,rfl⟩
    exact bd t ht
  rintro _ ⟨t,ht,rfl⟩
  exact ap t ht

#print axioms time_box
end
end GlobalEnvZ.Crossing.Net.SlowCore
