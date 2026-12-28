import NetSlowCoreAbundantProjection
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



theorem drift_path (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bd : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (pm : 0 < M)
    (mem : ∀ t, x t ∈ S) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    (i : Fin 8) (s t : ℝ) :
    |(x s i-v i)/M| ≤ 1 ∧
    |(x s i-v i)/M-(x t i-v i)/M| ≤ 10*P*|s-t| := by
  constructor
  · rw [abs_div,abs_of_pos pm,div_le_one pm]
    exact bd _ (mem s) i
  have h := time_bound (f := fun t => x t i) (fun t => hasDerivAt_pi.mp (dx t) i)
    (fun t => drift_velocity hk hm win hs hp bd (mem t) i) s t
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos pm,div_le_iff₀ pm]
  linarith only [h]

theorem drift_witness (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (ne : ∃ u ∈ S, u ≠ v) :
    ∃ M > 0, (∀ z ∈ S, ∀ i, |z i-v i| ≤ M) ∧
      ∃ x : ℝ → Species, (∀ t, x t ∈ S) ∧ (∀ t, HasDerivAt x (velocity k m E R (x t)) t) ∧
        (∃ i, |(x 0 i-v i)/M| = 1) ∧ ∀ (i : Fin 8) (s t : ℝ),
        |(x s i-v i)/M| ≤ 1 ∧ |(x s i-v i)/M-(x t i-v i)/M| ≤ 10*P*|s-t| := by
  obtain ⟨u,hu,ne⟩ := ne
  have peak (i : Fin 8) : ∃ z ∈ S, ∀ w ∈ S, |w i-v i| ≤ |z i-v i| := by
    obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z : Species => |z i-v i|) by fun_prop).continuousOn
    exact ⟨z,hz,fun _ h => mx h⟩
  choose z hz mx using peak
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => |z i i-v i|)
    Finset.univ_nonempty
  let M := |z j j-v j|
  have bd (w) (hw : w ∈ S) (i) : |w i-v i| ≤ M :=
    (mx i w hw).trans (best i (Finset.mem_univ _))
  have pm : 0 < M := by
    by_contra! l
    apply ne
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((bd u hu i).trans l))
  obtain ⟨x,hx,mem,dx⟩ := hs.lift _ (hz j)
  refine ⟨M,pm,bd,x,mem,dx,⟨j,?_⟩,drift_path hk hm win hs hp bd pm mem dx⟩
  rw [hx,abs_div,abs_of_pos pm]
  exact div_self pm.ne'

#print axioms drift_path
#print axioms drift_witness
end
end GlobalEnvZ.Crossing.Net.SlowCore
