import ResidenceSerialCompare
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def serialSampleRates : Fin 11 → ℝ :=
  ![46,48/7,218/7,1,204/7,1020/259,1,100,440/179,1,20]

def serialSampleA : State := ![1/20,7/20,7/20,1/10,259/10,1/10,179/20,1/20]
def serialSampleB : State := ![38664/861953,540099/1723906,540099/1723906,4310404/21548825,
  35248901/3078860,1905346/21548825,8,34560/861953]
def serialSampleC : State := ![13604/286081,380513/1144324,380513/1144324,8454083/57216200,
  82362259/4972990,5406017/57216200,17/2,12920/286081]
def serialTotalB : ℝ := 259773070086577/13269163067900
def serialTotalC : ℝ := 717074227675963/28453559043800

set_option maxHeartbeats 1200000 in
theorem serialSample_valid :
    (∀ i, 0 < serialSampleRates i) ∧ Growth.PositiveSteady serialSampleRates 1 1 35 serialSampleA ∧
    Growth.PositiveSteady serialSampleRates 1 1 serialTotalB serialSampleB ∧
    Growth.PositiveSteady serialSampleRates 1 1 serialTotalC serialSampleC := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals try unfold Growth.Steady; rw [envz_field]
  all_goals intro i; fin_cases i <;> norm_num [serialSampleRates,serialSampleA,serialSampleB,serialSampleC,serialTotalB,serialTotalC]

set_option maxHeartbeats 1400000 in
theorem serialSample_test :
    let a := panel 1 35 serialSampleA
    let b := panel 1 serialTotalB serialSampleB
    let c := panel 1 serialTotalC serialSampleC
    ¬ panelTest a b c ∧ serialTest a b c 13 ∧ measuredRate a b c = 109/8 ∧
    2 < bound a.data b.data ∧ exitRate a.data b.data < 29 ∧
    predictedADP a b c < 16*a.data.h ∧ Cut.ClassGlobal serialSampleRates 1 1 35 := by
  intro a b c
  obtain ⟨hk,hx,hz,hw⟩ := serialSample_valid
  have det : serialSampleA 5*serialSampleB 7 ≠ serialSampleB 5*serialSampleA 7 := by norm_num [serialSampleA,serialSampleB]
  have hy : serialSampleA 6 ≠ serialSampleB 6 := by norm_num [serialSampleA,serialSampleB]
  have rank : rankTest a b c ≠ 0 := by
    norm_num [rankTest,minor,Panel.boundPool,Panel.removal,Panel.transfer,Reading.free,
      a,b,c,panel,observe,serialSampleA,serialSampleB,serialSampleC,serialTotalB,serialTotalC]
  have id := identify hk zero_lt_one hx hz hw det hy rank
  have ad : predictedADP a b c = 1/20 := id.adp
  have pd : predictedDonor a b c = 1/10 := id.donor
  have exit : exitRate a.data b.data = 20 := by rw [id.exit]; norm_num [serialSampleRates]
  have slope : bound a.data b.data = 109/24 := by rw [id.slope]; norm_num [upper,serialSampleRates]
  have rel : predictedRelease a b c = 23/10 := by rw [id.release]; norm_num [serialSampleRates,serialSampleA]
  have t : measuredRate a b c = 109/8 := by
    rw [measuredRate,exit,ad,pd]
    norm_num [a,panel,Panel.load,Reading.free,observe,serialSampleA]
  have test : ¬ panelTest a b c := by
    simp only [panelTest,exit,t,rel,ad]
    norm_num [a,panel,observe,serialSampleA]
  have st : serialTest a b c 13 := by
    simp only [serialTest,transferTime,panelTime,exit,pd,ad]
    norm_num [travel,a,panel,observe,serialSampleA]
  refine ⟨test,st,t,by linarith,by linarith,?_,?_⟩
  · rw [ad]; norm_num [a,panel,observe,serialSampleA]
  refine serial_global hk zero_lt_one one_pos hx hz hw det hy rank ?_ ?_ ?_ 13 (by norm_num) st ?_ ?_
  · norm_num [serialSampleA]
  · norm_num [serialSampleA]
  · norm_num [serialSampleA]
  · change 13 ≤ exitRate a.data b.data
    rw [exit]; norm_num
  · change 13*(predictedADP a b c+a.data.h)+exitRate a.data b.data*a.data.h ≤ predictedRelease a b c
    rw [ad,exit,rel]
    norm_num [a,panel,observe,serialSampleA]

#print axioms serialSample_valid
#print axioms serialSample_test
end
end GlobalEnvZ.Residence
