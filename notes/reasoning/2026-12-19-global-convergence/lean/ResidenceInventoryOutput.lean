import ResidenceInventoryFamily
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem production_output {A B b N O v I : ℝ}
    (hB : 3.3 ≤ B) (hv : 0 < v) (hi : 0 < I) (bind : I+29 ≤ 3*v)
    (hb : 0 < b) (hn : 0 < N) (ho : 0 < O)
    (exit : 1.2 ≤ N+O) (release : 40*B*(1+8.4*b) ≤ A) :
    let k := productionRates A B b N O v I
    (∃ x, Growth.PositiveSteady k 1 1 35 x ∧ envzCons x = ![1,35] ∧
      8.4 ≤ x 6+x 7 ∧ x 6+x 7 < 8.91) ∧ Cut.ClassGlobal k 1 1 35 := by
  intro k
  have pb : 0 < B := by linarith
  have pa : 0 < A := lt_of_lt_of_le (by positivity) release
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k,productionRates] <;> positivity
  have trial := production_trial hB hv bind hb hn ho release
  have pu : 0 < needP k 1 35 (0.30*35) := by
    norm_num [needP,needC,k,productionRates]; positivity
  have pl : 0 < needP k 1 35 8.4 := by
    norm_num [needP,needC,k,productionRates]; positivity
  have up : 1 ≤ need k 1 35 (0.30*35) := by
    norm_num [need,needZ,needT,needC,k,productionRates] at pu ⊢
    linarith only [pu]
  have tight : 1-need k 1 35 8.4 ≤ 0.145*available k 1 1 35 8.4 := by
    norm_num [available,need,needZ,needT,needC,k,productionRates] at pl ⊢
    linarith only [pl]
  have a : 0.145*Sensor.ratio k*1 ≤ 1.2*((35 : ℝ)/35) := by
    norm_num [Sensor.ratio,k,productionRates]
    field_simp
    linarith only [hB]
  have e : 0.145*1 ≤ 1.2*((35 : ℝ)/35)*(k 9+k 10)*delay k := by
    norm_num [k,productionRates,delay]
    linarith only [exit]
  obtain ⟨⟨x,hx,tx,lo,_⟩,gas⟩ := inventory_prediction hk (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) trial (Or.inr up) tight a e
  refine ⟨⟨x,hx,tx,lo,?_⟩,gas⟩
  by_contra! h
  obtain ⟨_,_,_,_,_,bad⟩ := inventory hk (by norm_num) hx tx h
  have p : 0 < needP k 1 35 8.91 := by
    norm_num [needP,needC,k,productionRates]; positivity
  norm_num [need,needZ,needT,needC,k,productionRates] at p bad
  linarith only [p,bad]

#print axioms production_output
end
end GlobalEnvZ.Residence
