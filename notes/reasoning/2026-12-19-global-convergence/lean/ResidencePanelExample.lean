import ResidencePanelGlobal
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def sampleRates : Fin 11 → ℝ :=
  ![50,52/7,218/7,1,204/7,1020/259,1,100,440/179,1,20]

def sampleA : State := ![1/20,7/20,7/20,1/10,259/10,1/10,179/20,1/20]
def sampleB : State := ![41886/933955,585207/1867910,585207/1867910,934216/4669775,
  53469773/4671080,412894/4669775,8,7488/186791]
def sampleC : State := ![44213/929845,176681/531340,176681/531340,5496151/37193800,
  53539703/3233030,502027/5313400,17/2,8398/185969]
def totalB : ℝ := 7763600675429/396598047400
def totalC : ℝ := 303025038641107/12024867121400

set_option maxHeartbeats 1200000 in
theorem sample_valid :
    (∀ i, 0 < sampleRates i) ∧ Growth.PositiveSteady sampleRates 1 1 35 sampleA ∧
    Growth.PositiveSteady sampleRates 1 1 totalB sampleB ∧
    Growth.PositiveSteady sampleRates 1 1 totalC sampleC := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals try unfold Growth.Steady; rw [envz_field]
  all_goals intro i; fin_cases i <;> norm_num [sampleRates,sampleA,sampleB,sampleC,totalB,totalC]

set_option maxHeartbeats 1400000 in
theorem sample_test :
    let a := panel 1 35 sampleA
    let b := panel 1 totalB sampleB
    let c := panel 1 totalC sampleC
    panelTest a b c ∧ measuredRate a b c = 109/8 ∧
    2 < bound a.data b.data ∧ exitRate a.data b.data < 29 ∧
    predictedADP a b c < 16*a.data.h ∧ Cut.ClassGlobal sampleRates 1 1 35 := by
  intro a b c
  obtain ⟨hk,hx,hz,hw⟩ := sample_valid
  have det : sampleA 5*sampleB 7 ≠ sampleB 5*sampleA 7 := by norm_num [sampleA,sampleB]
  have hy : sampleA 6 ≠ sampleB 6 := by norm_num [sampleA,sampleB]
  have rank : rankTest a b c ≠ 0 := by
    norm_num [rankTest,minor,Panel.boundPool,Panel.removal,Panel.transfer,Reading.free,
      a,b,c,panel,observe,sampleA,sampleB,sampleC,totalB,totalC]
  have id := identify hk zero_lt_one hx hz hw det hy rank
  have ad : predictedADP a b c = 1/20 := id.adp
  have pd : predictedDonor a b c = 1/10 := id.donor
  have exit : exitRate a.data b.data = 20 := by rw [id.exit]; norm_num [sampleRates]
  have slope : bound a.data b.data = 109/26 := by rw [id.slope]; norm_num [upper,sampleRates]
  have rel : predictedRelease a b c = 5/2 := by rw [id.release]; norm_num [sampleRates,sampleA]
  have t : measuredRate a b c = 109/8 := by
    rw [measuredRate,exit,ad,pd]
    norm_num [a,panel,Panel.load,Reading.free,observe,sampleA]
  have test : panelTest a b c := by
    simp only [panelTest,exit,t,rel,ad]
    norm_num [a,panel,observe,sampleA]
  refine ⟨test,t,by linarith,by linarith,?_,?_⟩
  · rw [ad]; norm_num [a,panel,observe,sampleA]
  apply panel_global hk zero_lt_one one_pos hx hz hw det hy rank _ _ _ test
  all_goals norm_num [sampleA]

#print axioms sample_valid
#print axioms sample_test
end
end GlobalEnvZ.Residence
