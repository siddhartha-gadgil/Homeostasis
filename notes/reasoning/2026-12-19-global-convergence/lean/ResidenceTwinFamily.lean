import ResidenceTwinPools
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def twinState (P Q : ℝ) : State :=
  ![1/6,1/6,1/6,1/6,Q-1/6,1/6,P-1/6,1/6]

def twinRates (P Q : ℝ) : Fin 11 → ℝ :=
  ![12*P+4,12*P+6,12*P+4,1,12*P+2,(12*P+2)/(Q-1/6),1,12*P,
    (12*P+1)/(P-1/6),6*P,6*P]

set_option maxHeartbeats 1000000 in
theorem twin_family {P Q : ℝ} (hp : 13 ≤ P) (hq : 13 ≤ Q) :
    let k := twinRates P Q
    let x := twinState P Q
    (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 (P+Q) x ∧
      x 6+x 7 = P ∧ x 4+x 5 = Q ∧ k 2*k 4 ≤ k 1*(k 3+k 4) ∧
      k 7 = k 9+k 10 ∧ Cut.ClassGlobal k 1 1 (P+Q) := by
  have p : 0 < P := by linarith
  have r : 0 < Q-1/6 := by linarith
  have y : 0 < P-1/6 := by linarith
  simp only [one_div] at r y
  have p' : 0 < 6*P-1 := by linarith
  have q' : 0 < 6*Q-1 := by linarith
  have pp : 0 < P*6-1 := by linarith
  have qq : 0 < Q*6-1 := by linarith
  have hk : ∀ i, 0 < twinRates P Q i := by
    intro i; fin_cases i <;> simp [twinRates] <;> positivity
  have hx : Growth.PositiveSteady (twinRates P Q) 1 1 (P+Q) (twinState P Q) := by
    constructor
    · intro i; fin_cases i <;> norm_num [twinState] <;> linarith
    unfold Growth.Steady
    rw [envz_field]
    intro i; fin_cases i <;> simp [twinRates,twinState] <;> field_simp [r.ne',y.ne',pp.ne',qq.ne',p'.ne',q'.ne'] <;> ring
  have tx : envzCons (twinState P Q) = ![1,P+Q] := by
    ext i; fin_cases i <;> norm_num [envzCons,twinState]; ring
  let k := twinRates P Q
  have comp : k 2*k 4 ≤ k 1*(k 3+k 4) := by norm_num [k,twinRates]; linarith
  have eq : twinState P Q 6+twinState P Q 7 = P := by norm_num [twinState]
  refine ⟨hk,hx,eq,by norm_num [twinState],comp,by norm_num [twinRates]; ring,?_⟩
  apply twin_thirteen hk zero_le_one zero_lt_one hx tx _ comp
  · norm_num [twinRates]; linarith
  rw [eq,mul_one,add_sub_cancel_left]
  exact le_min hp hq

theorem twin_fraction {f R : ℝ} (hf : 0 < f) (hu : f < 1)
    (high : max (13/f) (13/(1-f)) ≤ R) :
    ∃ k x, (∀ i, 0 < k i) ∧ Growth.PositiveSteady k 1 1 R x ∧
      x 6+x 7 = f*R ∧ Cut.ClassGlobal k 1 1 R := by
  have p := (div_le_iff₀ hf).mp (max_le_iff.mp high).1
  have q := (div_le_iff₀ (sub_pos.mpr hu)).mp (max_le_iff.mp high).2
  obtain ⟨hk,hx,eq,_,_,_,global⟩ := twin_family (P := f*R) (Q := R-f*R)
    (by linarith only [p]) (by linarith only [q])
  rw [add_sub_cancel] at hx global
  exact ⟨_,_,hk,hx,eq,global⟩

#print axioms twin_family
#print axioms twin_fraction
end
end GlobalEnvZ.Residence
